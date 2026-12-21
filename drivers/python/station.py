"""Robo1 development station routes. Signaling and safety remain with the host app."""
import asyncio
import threading


class StationRouter:
    """Reconcile durable station rules with live capabilities and role attachments."""

    def __init__(self, handle, station="station1", on_change=None):
        self.on_change = on_change
        self._stopped = False
        self.handle = handle
        self.station = station
        self._lock = threading.Lock()
        self.rules = []
        self.facts = {}           # tuple(path) -> fact dict
        self.attachments = {}     # (role, login) -> True
        self.uplinks = {}         # host_path -> set(viewer_logins)
        self.cue_routes = set()   # (sender_login, host_cue_path)
        self._subs = []

    def start(self):
        self.handle.start_heartbeat(interval=0.4)
        # Load saved durable rules
        self.rules = self.handle.step("cap").step(self.station).step("rules").get()
        # Subscribe to live station capabilities AND role attachments
        self._subs.append(
            self.handle.step("cap").step(self.station).watch(self._on_station_event)
        )
        self._subs.append(
            self.handle.step("cap").step("attach").step(self.station).watch(self._on_attach_event)
        )

    def stop(self):
        with self._lock:
            self._stopped = True
            self._publish_locked({}, set())
        for s in self._subs:
            try:
                s.cancel()
            except Exception:
                pass
        self.handle.close()

    def _on_station_event(self, ev):
        with self._lock:
            if "facts" in ev:
                self.facts = {tuple(f["path"]): f for f in ev["facts"]}
            else:
                p = tuple(ev["path"])
                if ev["fact"] is None:
                    self.facts.pop(p, None)
                else:
                    self.facts[p] = ev["fact"]
            self._reconcile_locked()

    def _on_attach_event(self, ev):
        with self._lock:
            if "facts" in ev:
                self.attachments.clear()
                for f in ev["facts"]:
                    p = f["path"]
                    if len(p) == 5 and p[0] == "attach" and p[1] == self.station:
                        self.attachments[(p[2], p[4])] = True
            else:
                p = ev["path"]
                if len(p) == 5 and p[0] == "attach" and p[1] == self.station:
                    key = (p[2], p[4])
                    if ev["fact"] is None:
                        self.attachments.pop(key, None)
                    else:
                        self.attachments[key] = True
            self._reconcile_locked()

    def _reconcile_locked(self):
        if self._stopped:
            return
        rules = self.facts.get((self.station, "rules"), {}).get("value")
        self.rules = rules if isinstance(rules, list) else []
        hosts = {login for role, login in self.attachments if role == "host"}
        admitted_viewers = {login for (role, login) in self.attachments if role == "viewer"}
        cue_senders = {login for (role, login) in self.attachments if role == "cue_sender"}

        # Connected live streams advertised by active connections
        video_sources = [
            f for f in self.facts.values()
            if (f.get("manifest") or {}).get("stream", {}).get("kind") == "video"
            and (f.get("manifest") or {}).get("stream", {}).get("direction") == "send"
            and f.get("online", False)
            and f.get("ready", True)
            and f["owner"] in hosts
        ]
        connected_viewers = {
            f["owner"] for f in self.facts.values()
            if (f.get("manifest") or {}).get("stream", {}).get("kind") == "video"
            and (f.get("manifest") or {}).get("stream", {}).get("direction") == "recv"
            and f.get("online", False)
            and f.get("ready", True)
            and f["owner"] in admitted_viewers
        }
        cue_sinks = [
            f for f in self.facts.values()
            if (f.get("manifest") or {}).get("stream", {}).get("kind") == "cues"
            and (f.get("manifest") or {}).get("stream", {}).get("direction") == "recv"
            and f.get("online", False)
            and f.get("ready", True)
            and f["owner"] in hosts
        ]

        new_uplinks = {}
        new_cues = set()
        for rule in self.rules:
            if not isinstance(rule, dict):
                continue
            if (rule.get("kind"), rule.get("fromRole"), rule.get("toRole")) == ("video", "host", "viewer"):
                for src in video_sources:
                    if connected_viewers:
                        # Exactly ONE uplink per host source, fanned out to all admitted connected viewers
                        new_uplinks[tuple(src["path"])] = set(connected_viewers)
            elif (rule.get("kind"), rule.get("fromRole"), rule.get("toRole")) == ("cues", "cue_sender", "host"):
                for sink in cue_sinks:
                    for sender in cue_senders:
                        new_cues.add((sender, tuple(sink["path"])))
        self._publish_locked(new_uplinks, new_cues)

    def _publish_locked(self, new_uplinks, new_cues):
        if self.uplinks == new_uplinks and self.cue_routes == new_cues:
            return
        self.uplinks = new_uplinks
        self.cue_routes = new_cues
        if self.on_change:
            # Called on a driver reader thread. Hand off immediately to the media loop.
            self.on_change({k: frozenset(v) for k, v in new_uplinks.items()}, frozenset(new_cues))

    def snapshot(self):
        with self._lock:
            return (
                {k: set(v) for k, v in self.uplinks.items()},
                set(self.cue_routes),
            )


class WebRTCRoutes:
    """Own the tracks and channels on existing peers, leaving signaling to the caller.

    feed(path) returns a shared Robo1 StationFeed. viewer(login) returns its
    websocket and downstream RTCPeerConnection. cue_peer(login, path) returns
    the peer on which to open a channel. changed(peer) requests renegotiation.
    """

    def __init__(self, feed, viewer, cue_peer, changed):
        self.loop = asyncio.get_running_loop()
        self.feed = feed
        self.viewer = viewer
        self.cue_peer = cue_peer
        self.changed = changed
        self.tracks = {}
        self.channels = {}
        self._lock = asyncio.Lock()
        self._closed = False
        self._pending = set()

    def submit(self, uplinks, cues):
        self.loop.call_soon_threadsafe(self._enqueue, uplinks, cues)

    def _enqueue(self, uplinks, cues):
        if not self._closed:
            task = self.loop.create_task(self.apply(uplinks, cues))
            self._pending.add(task)
            task.add_done_callback(self._pending.discard)

    async def close(self):
        self._closed = True
        if self._pending:
            await asyncio.gather(*self._pending, return_exceptions=True)
        await self.apply({}, set())

    async def apply(self, uplinks, cues):
        async with self._lock:
            if self._closed:
                uplinks, cues = {}, set()
            wanted = {(path, login) for path, viewers in uplinks.items() for login in viewers}
            changed = set()
            # Revoke before adding replacements. Leave unrelated video senders alone.
            for key in self.channels.keys() - cues:
                self.channels.pop(key).close()
            for key in self.tracks.keys() - wanted:
                feed, ws, pc, sender, track = self.tracks.pop(key)
                sender.replaceTrack(None)
                track.stop()
                await feed.release(ws)
                changed.add(pc)
            for login, path in cues - self.channels.keys():
                pc = self.cue_peer(login, path)
                channel = pc.createDataChannel("/".join((*path, login)))
                self.channels[login, path] = channel
                changed.add(pc)
            for path, login in wanted - self.tracks.keys():
                feed = self.feed(path)
                ws, pc = self.viewer(login)
                track = None
                try:
                    track = await feed.subscribe(ws)
                    sender = pc.addTrack(track)
                except BaseException:
                    if track is not None:
                        track.stop()
                    await feed.release(ws)
                    raise
                self.tracks[path, login] = feed, ws, pc, sender, track
                changed.add(pc)
            for pc in changed:
                await self.changed(pc)
