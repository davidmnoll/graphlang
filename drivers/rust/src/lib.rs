//! graphlang driver for Rust.
//!
//! One kind of handle, as in `docs/protocol.md` section 9: a position and the grant that
//! reached it. Requests are issued only through handles.
//!
//! ```no_run
//! let node = graphlang::login(55433, "ada", "password").unwrap();
//! let rows = node.step("store").step("notes").read(serde_json::json!({"language": "type"})).unwrap();
//! node.step("cap").step("ada").step("echo").serve(|args, _caller| Ok(vec![args]), serde_json::json!({})).unwrap();
//! ```
//!
//! Blocking, with one reader thread per connection. Signed delegation uses `ssh-keygen` for
//! Ed25519 keys and signatures, so the only dependencies are `serde_json` and `sha2`.

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::process::{Command, Stdio};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex};
use std::time::Duration;

fn sha256_hex(data: &[u8]) -> String {
    Sha256::digest(data).iter().map(|b| format!("{b:02x}")).collect()
}

/// The head of a chain nothing has been written to.
pub fn genesis() -> String {
    format!("sha256:{}", sha256_hex(b""))
}

/// The form that is hashed. `serde_json` keeps object keys sorted and escapes strings the
/// way the instance's `canonical` does. Fractional numbers are not pinned down yet.
pub fn canonical(value: &Value) -> String {
    serde_json::to_string(value).expect("JSON values always serialize")
}

pub fn message_hash(path: &[String], verb: &str, body: &Value, prev: &str, auth: &Value) -> String {
    let env = json!({"v": 0, "path": path, "verb": verb, "body": body, "prev": prev, "auth": auth});
    format!("sha256:{}", sha256_hex(canonical(&env).as_bytes()))
}

#[derive(Debug)]
pub enum Error {
    /// The instance, or a capability's handler, refused.
    Refused { reason: String, detail: Value },
    /// A message that changes something was already delivered on an earlier connection.
    Duplicate,
    Io(String),
}

impl Error {
    pub fn reason(&self) -> &str {
        match self {
            Error::Refused { reason, .. } => reason,
            Error::Duplicate => "duplicate",
            Error::Io(_) => "io",
        }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

fn io<E: std::fmt::Display>(e: E) -> Error {
    Error::Io(e.to_string())
}

/// An Ed25519 key in OpenSSH's format, used through `ssh-keygen`.
#[derive(Clone)]
pub struct Key {
    path: String,
    pub public: String,
}

impl Key {
    pub fn open(path: &str) -> Result<Key> {
        let text = std::fs::read_to_string(format!("{path}.pub")).map_err(io)?;
        let mut parts = text.split_whitespace();
        let public = format!("{} {}", parts.next().unwrap_or(""), parts.next().unwrap_or(""));
        Ok(Key { path: path.to_string(), public })
    }

    pub fn generate(path: &str) -> Result<Key> {
        let done = Command::new("ssh-keygen")
            .args(["-q", "-t", "ed25519", "-N", "", "-C", "", "-f", path])
            .status()
            .map_err(io)?;
        if !done.success() {
            return Err(Error::Io("ssh-keygen failed".into()));
        }
        Key::open(path)
    }

    pub fn sign(&self, namespace: &str, data: &[u8]) -> Result<String> {
        let mut child = Command::new("ssh-keygen")
            .args(["-q", "-Y", "sign", "-f", &self.path, "-n", namespace])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(io)?;
        child.stdin.take().unwrap().write_all(data).map_err(io)?;
        let out = child.wait_with_output().map_err(io)?;
        String::from_utf8(out.stdout).map_err(io)
    }
}

fn step_bytes(root: &str, prev: &str, step: &Value) -> Vec<u8> {
    canonical(&json!({
        "root": root, "prev": prev, "id": step["id"], "to": step["to"],
        "caveats": step.get("caveats").cloned().unwrap_or(json!([])),
        "expires": step.get("expires").cloned().unwrap_or(Value::Null),
    }))
    .into_bytes()
}

/// Delegate onward, asking nobody: a longer chain for the holder of another key, which can
/// do only what `caveats` leaves. `id` must be new; any unguessable string will do.
pub fn extend(chain: &Value, key: &Key, to_public: &str, caveats: Value, id: &str) -> Result<Value> {
    let root = chain["root"].as_str().unwrap_or("").to_string();
    let mut prev = String::new();
    let mut steps = chain["steps"].as_array().cloned().unwrap_or_default();
    for step in &steps {
        prev = format!("sha256:{}", sha256_hex(&step_bytes(&root, &prev, step)));
    }
    let mut step = json!({"id": id, "to": to_public, "caveats": caveats});
    let sig = key.sign("graphlang-delegation", &step_bytes(&root, &prev, &step))?;
    step["sig"] = json!(sig);
    steps.push(step);
    Ok(json!({"root": root, "steps": steps}))
}

/// What a message is sent under: nothing, a session token, or a chain and its key.
#[derive(Clone)]
pub enum Auth {
    None,
    Token(String),
    Signed(Value, Key),
}

impl Auth {
    fn wire(&self) -> Value {
        match self {
            Auth::None => Value::Null,
            Auth::Token(t) => json!(t),
            Auth::Signed(chain, _) => chain.clone(),
        }
    }
}

type Handler = Arc<dyn Fn(Value, Value) -> Result<Vec<Value>> + Send + Sync>;
type Callback = Arc<dyn Fn(Value) + Send + Sync>;

#[derive(Default)]
struct Shared {
    waiting: HashMap<String, Sender<Value>>,
    subs: HashMap<String, Callback>,
    served: HashMap<String, (Handler, Auth)>,
    heads: HashMap<String, String>,
}

/// A connection to an instance. Cheap to clone; clones share the socket.
#[derive(Clone)]
pub struct Connection {
    writer: Arc<Mutex<TcpStream>>,
    shared: Arc<Mutex<Shared>>,
}

fn read_frame(stream: &mut TcpStream) -> std::io::Result<Value> {
    let mut header = [0u8; 4];
    stream.read_exact(&mut header)?;
    let mut data = vec![0u8; u32::from_be_bytes(header) as usize];
    stream.read_exact(&mut data)?;
    serde_json::from_slice(&data).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

impl Connection {
    pub fn open(port: u16) -> Result<Connection> {
        let stream = TcpStream::connect(("127.0.0.1", port)).map_err(io)?;
        let mut reader = stream.try_clone().map_err(io)?;
        let connection = Connection { writer: Arc::new(Mutex::new(stream)), shared: Arc::default() };
        let inbound = connection.clone();
        std::thread::spawn(move || {
            while let Ok(env) = read_frame(&mut reader) {
                inbound.dispatch(env);
            }
            // Whoever is waiting is woken by their sender being dropped.
            inbound.shared.lock().unwrap().waiting.clear();
        });
        Ok(connection)
    }

    pub fn close(&self) {
        let _ = self.writer.lock().unwrap().shutdown(std::net::Shutdown::Both);
    }

    fn dispatch(&self, env: Value) {
        let kind = env["path"][0].as_str().unwrap_or("").to_string();
        if kind == "cap" && env["verb"] == "goal" {
            let connection = self.clone();
            std::thread::spawn(move || connection.invoked(env));
            return;
        }
        let goal = env["body"]["goal"].as_str().unwrap_or("").to_string();
        let (waiter, sub) = {
            let shared = self.shared.lock().unwrap();
            (shared.waiting.get(&goal).cloned(), shared.subs.get(&goal).cloned())
        };
        if let Some(waiter) = waiter {
            let _ = waiter.send(env);
        } else if let Some(callback) = sub {
            if kind == "answer" {
                callback(env["body"]["value"].clone());
            } else {
                self.shared.lock().unwrap().subs.remove(&goal);
            }
        }
    }

    fn invoked(&self, env: Value) {
        let path: Vec<String> = env["path"].as_array().map(|a| a.iter().filter_map(|s| s.as_str().map(String::from)).collect()).unwrap_or_default();
        let entry = self.shared.lock().unwrap().served.get(&path.join("\n")).cloned();
        let Some((handler, auth)) = entry else { return };
        let goal = env["body"]["goal"].clone();
        let reply = |tag: &str, body: Value| {
            let mut p = vec![tag.to_string()];
            p.extend(path.iter().cloned());
            self.send(&p, "proof", body, &auth)
        };
        match handler(env["body"]["args"].clone(), env["body"]["from"].clone()) {
            Ok(values) => {
                for value in values {
                    if reply("answer", json!({"goal": goal, "value": value})).is_err() {
                        return; // the instance refused an answer and has told the asker
                    }
                }
                let _ = reply("end", json!({"goal": goal}));
            }
            Err(Error::Refused { reason, detail }) => {
                let _ = reply("refuse", json!({"goal": goal, "reason": reason, "detail": detail}));
            }
            Err(_) => {
                let _ = reply("refuse", json!({"goal": goal, "reason": "handler_error"}));
            }
        }
    }

    fn write(&self, env: &Value) -> Result<()> {
        let data = serde_json::to_vec(env).map_err(io)?;
        let mut stream = self.writer.lock().unwrap();
        stream.write_all(&(data.len() as u32).to_be_bytes()).map_err(io)?;
        stream.write_all(&data).map_err(io)
    }

    /// Send one message on its chain. Returns its hash, the replies up to the end (or the
    /// first reply, for a subscription), and the queue later replies arrive on.
    fn deliver(&self, path: &[String], verb: &str, body: &Value, auth: &Auth, first_only: bool) -> Result<(String, Vec<Value>, Receiver<Value>)> {
        let wire = auth.wire();
        let key = format!("{}\n{}", path.join("\n"), canonical(&wire));
        for _ in 0..6 {
            let prev = self.shared.lock().unwrap().heads.get(&key).cloned().unwrap_or_else(genesis);
            let goal = message_hash(path, verb, body, &prev, &wire);
            let (tx, rx) = channel();
            self.shared.lock().unwrap().waiting.insert(goal.clone(), tx);
            let mut env = json!({"v": 0, "path": path, "verb": verb, "body": body, "prev": prev, "auth": wire});
            if let Auth::Signed(_, signing) = auth {
                env["sig"] = json!(signing.sign("graphlang-message", goal.as_bytes())?);
            }
            self.write(&env)?;
            let mut replies = Vec::new();
            loop {
                let reply = match rx.recv_timeout(Duration::from_secs(60)) {
                    Ok(reply) => reply,
                    Err(RecvTimeoutError::Timeout) => return Err(Error::Io("no answer".into())),
                    Err(RecvTimeoutError::Disconnected) => return Err(Error::Io("connection closed".into())),
                };
                let kind = reply["path"][0].as_str().unwrap_or("").to_string();
                replies.push(reply);
                if first_only || kind == "end" || kind == "refuse" {
                    break;
                }
            }
            let last = replies.last().unwrap().clone();
            let kind = last["path"][0].as_str().unwrap_or("");
            let mut shared = self.shared.lock().unwrap();
            if !(first_only && kind == "answer") {
                shared.waiting.remove(&goal);
            }
            if kind == "refuse" {
                let reason = last["body"]["reason"].as_str().unwrap_or("").to_string();
                let detail = last["body"]["detail"].clone();
                if reason == "diverged" && detail["head"].as_str() != Some(&prev) {
                    if let Some(head) = detail["head"].as_str() {
                        shared.heads.insert(key.clone(), head.to_string());
                        continue;
                    }
                }
                let not_delivered = ["unauthorized", "forbidden", "invalid_envelope", "diverged", "bad_signature", "unsigned", "expired"];
                if !not_delivered.contains(&reason.as_str()) {
                    shared.heads.insert(key.clone(), goal);
                }
                return Err(Error::Refused { reason, detail });
            }
            shared.heads.insert(key.clone(), goal.clone());
            if kind == "end" && last["body"]["duplicate"] == true {
                let joined = path.join("/");
                if path[0] == "store" || path[0] == "node" || joined == "cap/login" || joined == "cap/session" {
                    continue;
                }
                return Err(Error::Duplicate);
            }
            return Ok((goal, replies, rx));
        }
        Err(Error::Io("could not deliver the message".into()))
    }

    /// Send one message and return its answers.
    pub fn send(&self, path: &[String], verb: &str, body: Value, auth: &Auth) -> Result<Vec<Value>> {
        let (_, replies, _) = self.deliver(path, verb, &body, auth, false)?;
        Ok(replies.into_iter().filter(|r| r["path"][0] == "answer").map(|r| r["body"]["value"].clone()).collect())
    }
}

/// A subscription. Dropping it does not cancel it; call `cancel`.
pub struct Subscription {
    handle: Handle,
    goal: String,
}

impl Subscription {
    pub fn cancel(self) -> Result<()> {
        self.handle.connection.shared.lock().unwrap().subs.remove(&self.goal);
        let mut path = vec!["end".to_string()];
        path.extend(self.handle.path.iter().cloned());
        self.handle.connection.send(&path, "proof", json!({"goal": self.goal}), &self.handle.auth).map(|_| ())
    }
}

/// A position and the grant that reached it.
#[derive(Clone)]
pub struct Handle {
    connection: Connection,
    auth: Auth,
    pub path: Vec<String>,
}

impl Handle {
    fn at(&self, path: &[&str]) -> Handle {
        Handle { connection: self.connection.clone(), auth: self.auth.clone(), path: path.iter().map(|s| s.to_string()).collect() }
    }

    fn about(&self) -> Handle {
        let mut path = vec!["manifest".to_string()];
        path.extend(self.path.iter().skip(1).cloned());
        Handle { connection: self.connection.clone(), auth: self.auth.clone(), path }
    }

    pub fn step(&self, key: &str) -> Handle {
        let mut path = self.path.clone();
        path.push(key.to_string());
        Handle { connection: self.connection.clone(), auth: self.auth.clone(), path }
    }

    /// Send a goal here. Returns the answers.
    pub fn read(&self, body: Value) -> Result<Vec<Value>> {
        self.connection.send(&self.path, "goal", body, &self.auth)
    }

    /// Send a proof here. Returns the answers.
    pub fn write(&self, body: Value) -> Result<Vec<Value>> {
        self.connection.send(&self.path, "proof", body, &self.auth)
    }

    fn first(&self, body: Value) -> Result<Value> {
        Ok(self.read(body)?.into_iter().next().unwrap_or(Value::Null))
    }

    /// Under `cap/`: a variable's value. Refused as `unbound` if nothing is bound.
    pub fn get(&self) -> Result<Value> {
        self.first(Value::Null)
    }

    pub fn set(&self, value: Value) -> Result<Value> {
        self.first(json!({"set": value}))
    }

    /// Under `cap/`: bind a variable here, with the instance as its handler.
    pub fn bind(&self, value: Value, manifest: Value) -> Result<()> {
        let mut m = manifest.as_object().cloned().unwrap_or_else(Map::new);
        m.insert("variable".into(), json!(true));
        self.about().write(json!({"manifest": m, "value": value})).map(|_| ())
    }

    pub fn inspect(&self) -> Result<Value> {
        self.about().first(Value::Null)
    }

    /// Under `cap/`: answer invocations here. The handler is given the arguments and who is
    /// asking, and returns the answers, or `Error::Refused` to refuse.
    pub fn serve<F>(&self, handler: F, manifest: Value) -> Result<()>
    where
        F: Fn(Value, Value) -> Result<Vec<Value>> + Send + Sync + 'static,
    {
        self.connection.shared.lock().unwrap().served.insert(self.path.join("\n"), (Arc::new(handler), self.auth.clone()));
        self.about().write(json!({"manifest": manifest})).map(|_| ())
    }

    /// Call `callback` with what is there now, and again for each change.
    pub fn subscribe<F>(&self, callback: F) -> Result<Subscription>
    where
        F: Fn(Value) + Send + Sync + 'static,
    {
        let callback: Callback = Arc::new(callback);
        let (goal, replies, later) = self.connection.deliver(&self.path, "goal", &json!({}), &self.auth, true)?;
        {
            let mut shared = self.connection.shared.lock().unwrap();
            shared.waiting.remove(&goal);
            shared.subs.insert(goal.clone(), callback.clone());
        }
        for env in replies.into_iter().chain(later.try_iter()) {
            if env["path"][0] == "answer" {
                callback(env["body"]["value"].clone());
            }
        }
        Ok(Subscription { handle: self.clone(), goal })
    }

    /// Under `cap/<prefix…>`: follow the capabilities below here.
    pub fn watch<F>(&self, callback: F) -> Result<Subscription>
    where
        F: Fn(Value) + Send + Sync + 'static,
    {
        let mut path = vec!["sub".to_string(), "manifest".to_string()];
        path.extend(self.path.iter().skip(1).cloned());
        Handle { connection: self.connection.clone(), auth: self.auth.clone(), path }.subscribe(callback)
    }

    /// Evaluate a term among the variables this account can see. `reference` refers to one.
    pub fn eval(&self, term: Value) -> Result<Vec<Value>> {
        let answer = self.at(&["cap", "eval"]).first(json!({"term": term}))?;
        Ok(answer["values"].as_array().cloned().unwrap_or_default())
    }

    pub fn session(&self) -> Result<Value> {
        self.at(&["cap", "session"]).first(Value::Null)
    }

    /// Start a delegation chain to the key written as `to_public`.
    pub fn delegate(&self, to_public: &str, caveats: Value, seconds: Option<u64>) -> Result<Value> {
        let mut body = json!({"to": to_public, "caveats": caveats});
        if let Some(s) = seconds {
            body["seconds"] = json!(s);
        }
        self.at(&["cap", "delegate"]).first(body)
    }

    pub fn revoke_step(&self, id: &str) -> Result<()> {
        self.at(&["revoke"]).write(json!({"id": id})).map(|_| ())
    }

    pub fn close(&self) {
        self.connection.close()
    }
}

/// A reference to the capability at a path, for use inside a term given to `eval`.
pub fn reference(path: &[&str]) -> Value {
    json!({"ref": path})
}

pub fn connect(port: u16, token: &str) -> Result<Handle> {
    Ok(Handle { connection: Connection::open(port)?, auth: Auth::Token(token.to_string()), path: vec![] })
}

pub fn signed(port: u16, chain: Value, key: Key) -> Result<Handle> {
    Ok(Handle { connection: Connection::open(port)?, auth: Auth::Signed(chain, key), path: vec![] })
}

pub fn login(port: u16, name: &str, password: &str) -> Result<Handle> {
    let connection = Connection::open(port)?;
    let path = vec!["cap".to_string(), "login".to_string()];
    let answers = connection.send(&path, "goal", json!({"login": name, "password": password}), &Auth::None)?;
    let token = answers.first().and_then(|a| a["token"].as_str()).ok_or_else(|| Error::Io("no token".into()))?.to_string();
    Ok(Handle { connection, auth: Auth::Token(token), path: vec![] })
}
