"""Smoke-test Lean hover/navigation and lean-fmt formatting after lake build."""

import asyncio
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class Client:
    def __init__(self, process):
        self.process = process
        self.request_id = 0

    async def send(self, **message):
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        await self.process.stdin.drain()

    async def request(self, method, params):
        self.request_id += 1
        await self.send(id=self.request_id, method=method, params=params)
        while True:
            headers = await self.process.stdout.readuntil(b"\r\n\r\n")
            length = next(int(line.split(b":", 1)[1]) for line in headers.splitlines()
                          if line.lower().startswith(b"content-length:"))
            message = json.loads(await self.process.stdout.readexactly(length))
            if "id" in message and "method" in message:
                await self.send(id=message["id"], result=None)
            elif message.get("id") == self.request_id:
                assert "error" not in message, (method, message)
                return message.get("result")

    async def open(self, path, text):
        document = {"uri": path.as_uri()}
        await self.send(method="textDocument/didOpen", params={"textDocument": {
            **document, "languageId": "lean4", "version": 1, "text": text,
        }})
        return document


async def check_server(command, check):
    process = await asyncio.create_subprocess_exec(
        *command, cwd=ROOT, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
    )
    try:
        client = Client(process)
        async with asyncio.timeout(60):
            await client.request("initialize", {
                "rootUri": ROOT.as_uri(),
                "capabilities": {"textDocument": {"definition": {"linkSupport": True}}},
            })
            await client.send(method="initialized", params={})
            await check(client)
            await client.request("shutdown", None)
            await client.send(method="exit")
            await process.wait()
    finally:
        if process.returncode is None:
            process.kill()
            await process.wait()


async def check_navigation(client):
    checks = [
        ("Reflex", ": Controls where", "ReflexExample.Controls", "Reflex", "structure Controls"),
        ("Reflex", "random.next", "Request Nat", "Reflex", "next : Request Nat"),
        ("Reflex", "root.reflex.enter", "enter : Request Unit", "Reflex", "enter : Request Unit := do"),
        ("PointExample", "friend.increase", "Request Unit", "AmountCounter", "increase : Int →"),
        ("SharedResourceExample", "    a1", "a1 : Request Unit", "SharedResourceExample", "a1 : Request Unit := do"),
        ("SharedResourceExample", "peer.a1", "Request Unit", "SharedResourceExample", "a1 : Request Unit"),
        ("SharedResourceExample", "b.b1", "b1 : Request Unit", "SharedResourceExample", "b1 : Request Unit := do"),
        ("TimedActionsExample", "peer.a1", "Action", "TimedActionsExample", "a1 : Action"),
        ("TimedActionsExample2", "peer.a1", "Nat → Action", "TimedActionsExample2", "a1 : Nat → Action"),
        ("InitIdleExample", "  idle", "CRO.CroSystem.idle", "../LeanCro/Static", "idle : Idle"),
        ("InitIdleExample", "a.updateX", "updateX : Action", "InitIdleExample", "updateX : Action := do"),
        ("InitIdleExample", "point.y +", "Point.y", "InitIdleExample", "y : UInt32"),
        ("InitIdleExample", "counter.read", "Request UInt32", "InitIdleExample", "read : Request UInt32"),
    ]
    documents = {}
    for source, marker, signature, target, declaration in checks:
        path = ROOT / "Examples" / f"{source}.lean"
        lines = path.read_text().splitlines()
        if path not in documents:
            documents[path] = await client.open(path, path.read_text())
        line, = [index for index, content in enumerate(lines) if marker in content]
        offset = 4 if marker.startswith(": ") else len(marker) - 2
        if marker == "point.y +":
            offset = len("point.")
        character = lines[line].index(marker) + offset
        params = {"textDocument": documents[path], "position": {"line": line, "character": character}}
        hover = await client.request("textDocument/hover", params)
        assert hover and signature in hover["contents"]["value"], (marker, hover)
        links = await client.request("textDocument/definition", params)
        target_path = (ROOT / "Examples" / f"{target}.lean").resolve()
        target_lines = target_path.read_text().splitlines()
        assert any(
            link["targetUri"] == target_path.as_uri()
            and declaration in target_lines[link["targetSelectionRange"]["start"]["line"]]
            for link in links or []
        ), (marker, links)
    print("Lean LSP resolves native interfaces, CRO handlers, and imported operation fields.")


async def check_formatting(client):
    path = ROOT / "Examples/AfterExample.lean"
    text = path.read_text().replace("LinkedCounter (env", "LinkedCounter(env").replace(
        "after (seconds 1) friend.tick", "after (seconds 1)friend.tick"
    )
    document = await client.open(path, text)
    edits = await client.request("textDocument/formatting", {
        "textDocument": document, "options": {"tabSize": 2, "insertSpaces": True},
    })
    assert len(edits) == 1, edits
    formatted = edits[0]["newText"]
    assert "structure Counter where" in formatted
    assert "reactive LinkedCounter (env" in formatted
    assert ": Counter where" in formatted
    assert "after (seconds 1) friend.tick" in formatted
    assert "where\n  root := CounterRoot env first second" in formatted
    path = ROOT / "Examples/SharedResourceExample.lean"
    text = path.read_text().replace("reactive A (env", "reactive A(env")
    document = await client.open(path, text)
    edits = await client.request("textDocument/formatting", {
        "textDocument": document, "options": {"tabSize": 2, "insertSpaces": True},
    })
    assert len(edits) == 1, edits
    formatted = edits[0]["newText"]
    assert "reactive A (env" in formatted
    assert "run : Request Unit := do\n    a1" in formatted
    assert "before (milliseconds 100) Action do\n" in formatted
    assert "\n        peer.a1\n" in formatted and "\n        b.b1\n" in formatted
    path = ROOT / "Examples/TimedActionsExample.lean"
    text = path.read_text().replace("(milliseconds 200) peer.a1", "(milliseconds 200)peer.a1")
    document = await client.open(path, text)
    edits = await client.request("textDocument/formatting", {
        "textDocument": document, "options": {"tabSize": 2, "insertSpaces": True},
    })
    assert len(edits) == 1, edits
    assert "after (milliseconds 500) before (milliseconds 200) peer.a1" in edits[0]["newText"]
    path = ROOT / "Examples/TimedActionsExample2.lean"
    text = path.read_text().replace("a1 (t : Nat)", "a1(t : Nat)")
    document = await client.open(path, text)
    edits = await client.request("textDocument/formatting", {
        "textDocument": document, "options": {"tabSize": 2, "insertSpaces": True},
    })
    assert len(edits) == 1, edits
    assert "a1 (t : Nat) : Action := before t do" in edits[0]["newText"]
    path = ROOT / "Examples/InitIdleExample.lean"
    text = path.read_text().replace("point.y := value", "point.y:=value")
    document = await client.open(path, text)
    edits = await client.request("textDocument/formatting", {
        "textDocument": document, "options": {"tabSize": 2, "insertSpaces": True},
    })
    assert len(edits) == 1, edits
    assert "point.x := point.y + counter.read" in edits[0]["newText"]
    assert "point.y := value" in edits[0]["newText"]
    print("Formatting LSP preserves native interfaces and formats reactive headers and delayed sends.")


async def main():
    await check_server(["lake", "serve", "--", str(ROOT)], check_navigation)
    await check_server(["lake", "exe", "lean-fmt", "lsp", "--root", str(ROOT)], check_formatting)


if __name__ == "__main__":
    asyncio.run(main())
