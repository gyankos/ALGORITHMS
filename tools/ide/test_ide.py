"""A browser test of the IDE (playwright, Chromium): start the server, open a specification with
injections, check the injection tree, Ctrl+click on @inject, a syntax error underlined in an injected
file, the hints; compile, and draw every view; replay a run.

    pip install playwright && playwright install chromium     (or: CHROME=/path/to/chrome)
    python3 tools/ide/test_ide.py [--shots DIR]

GNU GPL v3 or later (see COPYING).
"""
import asyncio
import os
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

from playwright.async_api import async_playwright

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent / "examples" / "specs"
PORT = 8799


async def main(shots):
    server = subprocess.Popen([sys.executable, str(HERE / "server.py"), "--root", str(ROOT), "--port", str(PORT)])
    try:
        for _ in range(60):
            try:
                urllib.request.urlopen(f"http://127.0.0.1:{PORT}/api/config")
                break
            except OSError:
                time.sleep(0.5)
        async with async_playwright() as p:
            chrome = os.environ.get("CHROME")
            b = await p.chromium.launch(**({"executable_path": chrome} if chrome else {}), args=["--no-sandbox"])
            pg = await b.new_page(viewport={"width": 1600, "height": 1000})
            errors = []
            pg.on("pageerror", lambda e: errors.append(str(e)) if str(e) != "Canceled" else None)  # (Monaco cancels its pending work)
            ready = "typeof ide !== 'undefined' && ide.outline && ide.outline.injections"

            async def shot(name):
                if shots:
                    await pg.screenshot(path=str(Path(shots) / f"{name}.png"))

            await pg.goto(f"http://127.0.0.1:{PORT}/?file=ecs_injected/ecs.orch")
            await pg.wait_for_function(ready, timeout=60000)
            await pg.wait_for_function("document.getElementById('inject-tree').innerText.includes('loop.orch')", timeout=20000)
            tree = await pg.inner_text("#inject-tree")
            assert all(x in tree for x in ("ontologies.orch", "systems/all.orch", "world_systems.orch", "loop.orch")), tree
            await shot("editor")
            # Ctrl+click on @inject "systems/all.orch": the file opens
            line = await pg.evaluate("ide.editor.getModel().getLinesContent().findIndex(l => l.includes('systems/all.orch')) + 1")
            await pg.evaluate(f"ide.editor.setPosition({{lineNumber: {line}, column: 12}})")
            await pg.evaluate("ide.editor.trigger('test', 'editor.action.revealDefinition')")
            await pg.wait_for_timeout(1000)
            assert (await pg.evaluate("ide.currentFile")).endswith("systems/all.orch")
            # a syntax error in an injected file: underlined there
            await pg.evaluate("ide.openFile(ide.absolute('ecs_injected/world.orch'))")
            await pg.wait_for_timeout(500)
            await pg.evaluate("ide.editor.getModel().applyEdits([{range: new ide.monaco.Range(5, 26, 5, 27), text: ''}])")
            await pg.wait_for_timeout(1500)
            markers = await pg.evaluate("ide.monaco.editor.getModelMarkers({}).map(m => [m.resource.path.split('/').pop(), m.startLineNumber])")
            assert ["world.orch", 5] in markers, markers
            await pg.evaluate("ide.editor.getModel().undo()")
            await pg.wait_for_timeout(1500)
            # the hints after "call Projectiles."
            await pg.evaluate("ide.openFile(ide.absolute('ecs_injected/rules.orch'))")
            await pg.wait_for_timeout(500)
            await pg.evaluate("const m = ide.editor.getModel(), n = m.getLineCount(); m.applyEdits([{range: new ide.monaco.Range(n, 1, n, 1), text: '\\nproperty x : always [call Projectiles.'}]); ide.editor.setPosition({lineNumber: n + 1, column: 40}); ide.editor.focus();")
            await pg.evaluate("ide.editor.trigger('t', 'editor.action.triggerSuggest', {})")
            await pg.wait_for_timeout(1200)
            hints = await pg.inner_text(".suggest-widget")
            assert "fire" in hints, hints
            await shot("hints")
            await pg.evaluate("ide.editor.getModel().undo()")
            # a declarative specification: compile, and every view
            await pg.goto(f"http://127.0.0.1:{PORT}/?file=ecs_placed.orch&compile=1")
            await pg.wait_for_function("typeof ide !== 'undefined' && ide.compiled", timeout=180000)
            assert await pg.evaluate("ide.compiled.report.certified")
            for tab in ("spec", "align", "onto", "comp", "runs", "report"):
                await pg.evaluate(f"ide.showTab('{tab}')")
                await pg.wait_for_timeout(2000)
                await shot(tab)
            assert await pg.locator(".block.generated[data-name='Collision']").count() == 1
            assert await pg.locator("#comp-svg svg").count() == 1
            # replay: 40 steps, the player first
            await pg.evaluate("ide.showTab('runs')")
            for _ in range(40):
                await pg.click("#rp-step")
            await pg.wait_for_timeout(1000)
            steps = await pg.evaluate("runsView.replay.steps")
            assert steps["player"] > 0 and sum(steps.values()) == 40, steps
            await shot("replay")
            assert not errors, errors
            await b.close()
    finally:
        server.terminate()
    print("ide test passed")


if __name__ == "__main__":
    shots = sys.argv[sys.argv.index("--shots") + 1] if "--shots" in sys.argv else None
    asyncio.run(main(shots))
