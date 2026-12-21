"""Loopback test with Robo1's StationFeed, synthetic video and no STUN servers."""
import asyncio
import unittest
from unittest.mock import AsyncMock, patch

from aiortc import RTCConfiguration, RTCPeerConnection, RTCSessionDescription, VideoStreamTrack
from app.station_feed import StationFeed
from station import StationRouter, WebRTCRoutes


class StationMediaTest(unittest.IsolatedAsyncioTestCase):
    async def test_media(self):
        def peer():
            pc = RTCPeerConnection(RTCConfiguration(iceServers=[]))
            self.addAsyncCleanup(pc.close)
            return pc

        host = AsyncMock()
        feed = StationFeed(host)
        upstream = peer()

        async def signal(message):
            if message["type"] == "station_feed_offer":
                await upstream.setRemoteDescription(RTCSessionDescription(message["sdp"], "offer"))
                transceiver = upstream.getTransceivers()[0]
                transceiver.direction = "sendonly"
                transceiver.sender.replaceTrack(VideoStreamTrack())
                await upstream.setLocalDescription(await upstream.createAnswer())
                await feed.answer(dict(message, sdp=upstream.localDescription.sdp))

        host.send_json.side_effect = signal
        viewers = {login: (AsyncMock(), peer()) for login in ("a", "b")}
        peers = {pc: peer() for _, pc in viewers.values()}
        messages = asyncio.Queue()
        for pc in peers.values():
            pc.on("datachannel", lambda ch: ch.on("message", messages.put_nowait))

        async def changed(pc):
            other = peers[pc]
            await pc.setLocalDescription(await pc.createOffer())
            await other.setRemoteDescription(pc.localDescription)
            await other.setLocalDescription(await other.createAnswer())
            await pc.setRemoteDescription(other.localDescription)

        routes = WebRTCRoutes(lambda path: feed, viewers.__getitem__,
                              lambda login, path: viewers[login][1], changed)
        self.addAsyncCleanup(routes.close)
        camera, cues = ("station", "host", "camera"), ("station", "host", "cues")
        router = StationRouter(None, "station", routes.submit)
        def roles(sender):
            router._on_attach_event({"facts": [
                {"path": ["attach", "station", role, "seat", login]} for role, login in
                [("host", "phone"), ("viewer", "a"), ("viewer", "b"), ("cue_sender", sender)]
            ]})

        def stream(path, owner, kind, direction):
            return {"path": list(path), "owner": owner, "online": True,
                    "manifest": {"stream": {"kind": kind, "direction": direction}}}

        async def settle():
            await asyncio.sleep(0)  # allow the thread-safe submission to reach the media loop
            await asyncio.gather(*routes._pending)

        roles("a")
        with patch("app.station_feed.RTCPeerConnection", side_effect=peer):
            router._on_station_event({"facts": [
                {"path": ["station", "rules"], "value": [
                    {"kind": "video", "fromRole": "host", "toRole": "viewer"},
                    {"kind": "cues", "fromRole": "cue_sender", "toRole": "host"}]},
                stream(camera, "phone", "video", "send"), stream(cues, "phone", "cues", "recv"),
                stream(("station", "a"), "a", "video", "recv"),
                stream(("station", "b"), "b", "video", "recv"),
            ]})
            await settle()
            self.assertEqual(host.send_json.await_count, 1)
            frames = await asyncio.wait_for(asyncio.gather(*(
                pc.getReceivers()[0].track.recv() for pc in peers.values())), timeout=8)
            self.assertTrue(all(frame.width > 0 for frame in frames))
            original = dict(routes.tracks)
            channel = routes.channels["a", cues]
            async with asyncio.timeout(5):
                while channel.readyState != "open":
                    await asyncio.sleep(.02)
                channel.send("test")
                self.assertEqual(await messages.get(), "test")
            roles("b")
            await settle()
            self.assertEqual(original, routes.tracks)
            self.assertIn(channel.readyState, ("closing", "closed"))
            self.assertIn(("b", cues), routes.channels)
            router._on_station_event({"path": ["station", "rules"], "fact": None})
            await settle()
            self.assertFalse(routes.channels or routes.tracks)
            self.assertIsNone(feed.upstream)


if __name__ == "__main__":
    unittest.main()
