//! Runs the driver against a real instance:
//! GRAPHLANG_NODE=/path/to/graphlang-node cargo test
use graphlang::{extend, login, reference, signed, Error, Key};
use serde_json::{json, Value};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Duration;

fn refused<T: std::fmt::Debug>(result: graphlang::Result<T>, reason: &str) {
    match result {
        Err(e) => assert_eq!(e.reason(), reason, "{e:?}"),
        Ok(v) => panic!("expected {reason}, got {v:?}"),
    }
}

#[test]
fn against_an_instance() {
    let Ok(binary) = std::env::var("GRAPHLANG_NODE") else {
        eprintln!("GRAPHLANG_NODE is not set; skipping");
        return;
    };
    let root = std::env::temp_dir().join(format!("graphlang-rs-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let password = "correct horse battery staple";
    let run = |args: &[&str]| {
        Command::new(&binary).args(args).current_dir(&root)
            .env("GRAPHLANG_PASSWORD", password).env("GRAPHLANG_PORT", "55445")
            .stdout(Stdio::null()).spawn().unwrap()
    };
    assert!(run(&["add-admin", "ada"]).wait().unwrap().success());
    let mut server = run(&[]);
    std::thread::sleep(Duration::from_secs(1));
    let outcome = std::panic::catch_unwind(|| {
        let ada = login(55445, "ada", password).unwrap();
        assert_eq!(ada.session().unwrap()["login"], "ada");
        refused(login(55445, "ada", "wrong").map(|_| ()), "unauthorized");

        // Store: two chained commits and a query by type.
        let commits = ada.step("commit").step("public");
        let empty = "0".repeat(64);
        let first = commits.read(json!({"transaction": {"base": empty, "message": "one",
            "changes": [{"scope": "public", "add": ["héllo\t😀"], "remove": []}]}})).unwrap();
        commits.read(json!({"transaction": {"base": first[0]["id"], "message": "two",
            "changes": [{"scope": "public", "add": [7], "remove": []}]}})).unwrap();
        let rows = ada.step("store").step("public").read(json!({"language": "type", "spec": {"shapes": ["any"], "refined": false}})).unwrap();
        let rows = rows[0]["rows"].as_array().unwrap();
        assert!(rows.contains(&json!("héllo\t😀")) && rows.contains(&json!(7)));

        // Variables, unbound names, evaluation.
        let board = ada.step("cap").step("ada").step("board");
        board.step("status").bind(json!("idle"), json!({})).unwrap();
        assert_eq!(board.step("status").get().unwrap(), "idle");
        assert_eq!(board.step("status").set(json!("busy")).unwrap(), "busy");
        refused(board.step("nothing").get(), "unbound");
        assert_eq!(ada.eval(json!({"now": reference(&["ada", "board", "status"]), "n": [1, -2]})).unwrap(),
            vec![json!({"now": "busy", "n": [1, -2]})]);
        refused(ada.eval(reference(&["ada", "nowhere"])), "unbound");

        // A capability served here and invoked from another connection.
        board.step("clock").serve(|_args, caller| Ok(vec![json!({"by": caller["login"], "tick": 41})]), json!({})).unwrap();
        let other = login(55445, "ada", password).unwrap();
        assert_eq!(other.step("cap").step("ada").step("board").step("clock").read(json!({})).unwrap(), vec![json!({"by": "ada", "tick": 41})]);
        assert_eq!(other.eval(json!([reference(&["ada", "board", "clock"])])).unwrap(), vec![json!([{"by": "ada", "tick": 41}])]);
        board.step("no").serve(|_, _| Err(Error::Refused { reason: "not_today".into(), detail: Value::Null }), json!({})).unwrap();
        refused(other.step("cap").step("ada").step("board").step("no").read(json!({})), "not_today");

        // Following changes.
        let seen = Arc::new(Mutex::new(Vec::new()));
        let sink = seen.clone();
        let watch = board.watch(move |event| sink.lock().unwrap().push(event)).unwrap();
        other.step("cap").step("ada").step("board").step("status").set(json!("ready")).unwrap();
        std::thread::sleep(Duration::from_millis(300));
        assert_eq!(seen.lock().unwrap().last().unwrap()["fact"]["value"], "ready");
        watch.cancel().unwrap();

        // Signed delegation.
        let k1 = Key::generate(root.join("k1").to_str().unwrap()).unwrap();
        let k2 = Key::generate(root.join("k2").to_str().unwrap()).unwrap();
        let chain = ada.delegate(&k1.public, json!([{"path": ["cap", "ada", "board", "**"]}, {"path": ["cap", "eval"]}]), Some(3600)).unwrap();
        let bot = signed(55445, chain.clone(), k1.clone()).unwrap();
        let status = |h: &graphlang::Handle| h.step("cap").step("ada").step("board").step("status").get();
        assert_eq!(status(&bot).unwrap(), "ready");
        refused(bot.step("store").step("public").read(json!({})), "forbidden");
        refused(status(&signed(55445, chain.clone(), k2.clone()).unwrap()), "bad_signature");
        let onward = extend(&chain, &k1, &k2.public, json!([{"path": ["cap", "ada", "board", "status"]}]), "step-two").unwrap();
        let sub = signed(55445, onward, k2).unwrap();
        assert_eq!(status(&sub).unwrap(), "ready");
        refused(sub.step("cap").step("ada").step("board").step("clock").read(json!({})), "forbidden");
        ada.revoke_step(chain["steps"][0]["id"].as_str().unwrap()).unwrap();
        refused(status(&sub), "forbidden");
    });
    let _ = server.kill();
    if let Err(panic) = outcome {
        std::panic::resume_unwind(panic);
    }
}
