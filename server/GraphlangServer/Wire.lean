import GraphlangEngine.Socket
import Leancrypto.Codec.Base64

/-!
# Two framings on one port

`docs/protocol.md` section 8: over TCP an envelope follows a four-byte length; over a
WebSocket it is one text message. Browsers can only do the second. A connection says which
it is by its first bytes: an HTTP request is a WebSocket being opened, and anything else is
a length.

Only what the protocol needs of RFC 6455 is here: the opening handshake, text messages
(fragmented or not), ping, and close. No extensions, no subprotocols.
-/

namespace Graphlang.Wire
open Std Async Lean

/-! ### SHA-1, which the WebSocket handshake asks for -/

private def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

private def word (bytes : ByteArray) (i : Nat) : UInt32 :=
  (bytes[i]!.toUInt32 <<< 24) ||| (bytes[i+1]!.toUInt32 <<< 16) ||| (bytes[i+2]!.toUInt32 <<< 8) ||| bytes[i+3]!.toUInt32

def sha1 (message : ByteArray) : ByteArray := Id.run do
  let bits := message.size * 8
  let mut data := message.push 0x80
  while data.size % 64 != 56 do data := data.push 0
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do data := data.push (bits >>> shift).toUInt8
  let mut h : Array UInt32 := #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]
  for block in [0:data.size / 64] do
    let mut w : Array UInt32 := Array.replicate 80 0
    for t in [0:16] do w := w.set! t (word data (block * 64 + t * 4))
    for t in [16:80] do w := w.set! t (rotl (w[t-3]! ^^^ w[t-8]! ^^^ w[t-14]! ^^^ w[t-16]!) 1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    for t in [0:80] do
      let (f, k) : UInt32 × UInt32 :=
        if t < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999)
        else if t < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if t < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
        else (b ^^^ c ^^^ d, 0xCA62C1D6)
      let temp := rotl a 5 + f + e + k + w[t]!
      e := d; d := c; c := rotl b 30; b := a; a := temp
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e]
  let mut out := ByteArray.empty
  for x in h do
    for shift in [24, 16, 8, 0] do out := out.push (x >>> shift.toUInt32).toUInt8
  return out

-- The example in RFC 6455, checked when this file is built.
#guard Leancrypto.Codec.Base64.encodeString (sha1 "dGhlIHNhbXBsZSBub25jZQ==258EAFA5-E914-47DA-95CA-C5AB0DC85B11".toUTF8)
    == "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="

/-! ### Reading bytes -/

/-- A connection with what has been received and not yet used. -/
structure Reader where
  client : TCP.Socket.Client
  pending : IO.Ref ByteArray

def Reader.new (client : TCP.Socket.Client) : IO Reader := return ⟨client, ← IO.mkRef .empty⟩

def Reader.take (r : Reader) (n : Nat) (idleMs : Nat := 0) (pingMs : Nat := 0)
    (sendPing : Bool := false) : Async ByteArray := do
  let mut lastActive ← IO.monoMsNow
  let mut lastPing := lastActive
  while (← r.pending.get).size < n do
    let chunk ← if idleMs > 0 then do
        let now ← IO.monoMsNow
        let elapsed := now - lastActive
        if elapsed ≥ idleMs then
          throw (IO.userError "idle timeout")
        let remIdle := idleMs - elapsed
        let waitMs :=
          if sendPing && pingMs > 0 then
            let sincePing := now - lastPing
            if sincePing ≥ pingMs then 1 else min remIdle (pingMs - sincePing)
          else remIdle
        let res ← Selectable.one #[
          .case (r.client.recvSelector 65536) (fun c => pure (some c)),
          .case (← Selector.sleep (.ofNat (max 1 waitMs))) (fun _ => pure none)]
        match res with
        | some c =>
          lastActive ← IO.monoMsNow
          lastPing := lastActive
          pure c
        | none =>
          let now' ← IO.monoMsNow
          if now' - lastActive ≥ idleMs then
            throw (IO.userError "idle timeout")
          if sendPing && pingMs > 0 && now' - lastPing ≥ pingMs then
            r.client.send (ByteArray.mk #[0x89, 0x00])
            lastPing := now'
          continue
      else
        r.client.recv? 65536
    let some chunk := chunk | throw (IO.userError "connection closed")
    if chunk.isEmpty then throw (IO.userError "connection closed")
    r.pending.modify (· ++ chunk)
  let have_ ← r.pending.get
  r.pending.set (have_.extract n have_.size)
  return have_.extract 0 n

/-- Bytes up to and including a blank line: the head of an HTTP request. -/
def Reader.head (r : Reader) : Async String := do
  let mut out := ByteArray.empty
  while !(out.size ≥ 4 && out.extract (out.size - 4) out.size == "\r\n\r\n".toUTF8) do
    if out.size > 16384 then throw (IO.userError "request too large")
    out := out ++ (← r.take 1)
  let some text := String.fromUTF8? out | throw (IO.userError "expected text")
  return text

/-! ### The two framings -/

inductive Framing where
  | length
  | webSocket

def maxFrame := 16 * 1024 * 1024

def parse (bytes : ByteArray) : Async Lean.Json := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "Expected UTF-8")
  let .ok json := PuddingDB.Wire.parseJson text | throw (IO.userError "Expected JSON")
  return json

/-- Decide which framing a new connection uses, answering the handshake if it is a WebSocket. -/
def Reader.open (r : Reader) : Async (Framing × Option ByteArray) := do
  let first ← r.take 4
  unless first == "GET ".toUTF8 do return (.length, some first)
  let head ← r.head
  let key := (head.splitOn "\r\n").findSome? fun line =>
    match line.splitOn ":" with
    | name :: rest => if name.trimAscii.toString.toLower == "sec-websocket-key" then some (":".intercalate rest).trimAscii.toString else none
    | _ => none
  let some key := key | throw (IO.userError "not a WebSocket request")
  let accept := Leancrypto.Codec.Base64.encodeString (sha1 (key ++ "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").toUTF8)
  r.client.send ("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" ++
    "Sec-WebSocket-Accept: " ++ accept ++ "\r\n\r\n").toUTF8
  return (.webSocket, none)

private def number (bytes : ByteArray) : Nat := bytes.foldl (init := 0) fun acc b => acc * 256 + b.toNat

private def wsFrame (opcode : UInt8) (payload : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty.push (0x80 ||| opcode)
  let n := payload.size
  if n < 126 then out := out.push n.toUInt8
  else if n < 65536 then out := (out.push 126).push (n >>> 8).toUInt8 |>.push n.toUInt8
  else
    out := out.push 127
    for shift in [56, 48, 40, 32, 24, 16, 8, 0] do out := out.push (n >>> shift).toUInt8
  return out ++ payload

/-- The next envelope. `first` is the length header already read while deciding the framing.
When `idleMs > 0`, silent connections are dropped after `idleMs` ms (with server-initiated
WebSocket pings every `pingMs` ms when using WebSocket framing). -/
def Reader.next (r : Reader) (framing : Framing) (first : Option ByteArray := none)
    (idleMs : Nat := 0) (pingMs : Nat := 0) : Async Lean.Json := do
  match framing with
  | .length =>
    let n := number (← match first with | some h => pure h | none => r.take 4 idleMs 0 false)
    unless n > 0 && n ≤ maxFrame do throw (IO.userError "Invalid frame length")
    parse (← r.take n idleMs 0 false)
  | .webSocket =>
    let mut message := ByteArray.empty
    repeat
      let header ← r.take 2 idleMs pingMs true
      let fin := header[0]! &&& 0x80 != 0
      let opcode := header[0]! &&& 0x0F
      -- A client's frames are masked; one that is not is a protocol error.
      unless header[1]! &&& 0x80 != 0 do throw (IO.userError "unmasked frame")
      let short := (header[1]! &&& 0x7F).toNat
      let n ← if short == 126 then pure (number (← r.take 2 idleMs 0 false)) else if short == 127 then pure (number (← r.take 8 idleMs 0 false)) else pure short
      unless message.size + n ≤ maxFrame do throw (IO.userError "Frame exceeds size limit")
      let mask ← r.take 4 idleMs 0 false
      let masked ← r.take n idleMs 0 false
      let payload := Id.run do
        let mut out := ByteArray.emptyWithCapacity n
        for i in [0:n] do out := out.push (masked[i]! ^^^ mask[i % 4]!)
        return out
      if opcode == 8 then throw (IO.userError "closed")
      else if opcode == 9 then r.client.send (wsFrame 10 payload)
      else if opcode == 10 then pure ()
      else
        message := message ++ payload
        if fin then break
    parse message

def write (client : TCP.Socket.Client) (framing : Framing) (j : Lean.Json) : Async Unit := do
  let data := j.compress.toUTF8
  unless data.size ≤ maxFrame do throw (IO.userError "Frame exceeds size limit")
  match framing with
  | .length =>
    client.sendAll #[ByteArray.mk (#[24, 16, 8, 0].map fun shift => (data.size >>> shift).toUInt8), data]
  | .webSocket => client.send (wsFrame 1 data)

end Graphlang.Wire
