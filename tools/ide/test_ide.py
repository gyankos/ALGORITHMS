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
import shutil
import tempfile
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
            pg.on("pageerror", lambda e: errors.append(str(e) + " @ " + str(getattr(e, "stack", ""))[:3000]) if str(e) != "Canceled" else None)  # (Monaco cancels its pending work)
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
            # replay on the compact runs (one transaction a step): to the end, the player first; the
            # steps counted are the transactions' costs -- the certification's model, as the CAF code's
            await pg.evaluate("ide.showTab('runs')")
            assert await pg.inner_text("#runs-mode") == "compact"
            # (the verified LTS, reduced, its chains of plain steps merged: a client's steps so far end at its
            # measured cost)
            for _ in range(400):
                if "the run is over" in await pg.inner_text("#replay-next"):
                    break
                await pg.evaluate("document.getElementById('rp-step').click()")
            taken = await pg.evaluate("runsView.replay.history.length")
            assert 0 < taken and "the run is over" in await pg.inner_text("#replay-next"), taken
            steps = await pg.evaluate("runsView.replay.steps")
            assert steps == {"player": 83, "enemy": 33}, steps  # (the atomic blocks: one transaction each)
            await shot("replay")
            # every step: the LTS where the properties are checked
            await pg.click("#runs-mode")
            await pg.wait_for_timeout(1500)
            assert await pg.inner_text("#runs-mode") == "every step"
            assert await pg.evaluate("runsView.L.stores.length") > 1000  # (every step: no chain merged)
            await pg.click("#runs-mode")
            # a fully declarative specification: the ontology its TBox describes
            await pg.goto(f"http://127.0.0.1:{PORT}/?file=ecs_declarative.orch&compile=1")
            await pg.wait_for_function("typeof ide !== 'undefined' && ide.compiled", timeout=600000)
            os_ = await pg.evaluate("ide.compiled.deployed.ontologies.map(o => [o.name, o.derived, o.concepts.map(c => c.name)])")
            assert os_ and os_[0][0] == "TBox" and os_[0][1] and "Entity" in os_[0][2] and "Position" in os_[0][2], os_
            await pg.evaluate("ide.showTab('onto')")
            await pg.wait_for_timeout(2000)
            assert "derived from the TBox" in await pg.inner_text("#view-onto")
            await shot("onto_tbox")
            # Generate CAF (C++): the folder dialog, the project written
            out = Path(tempfile.mkdtemp(prefix="caf-ide-"))
            await pg.goto(f"http://127.0.0.1:{PORT}/?file=shop.orch")
            await pg.wait_for_function(ready, timeout=60000)
            await pg.click("#btn-caf")
            await pg.wait_for_function("document.getElementById('caf-list').options.length > 0", timeout=10000)
            await pg.fill("#caf-dir", str(out))
            await pg.press("#caf-dir", "Enter")
            await pg.wait_for_timeout(500)
            assert await pg.input_value("#caf-new") == "shop_caf"
            await pg.click("#caf-ok")
            await pg.wait_for_function("document.getElementById('caf-result').textContent.includes('files written')", timeout=600000)
            await shot("caf")
            for f in ("CMakeLists.txt", "Makefile", "cluster.ini", "src/main.cpp", "src/architecture.cpp", "runtime/orch_runtime.cpp"):
                assert (out / "shop_caf" / f).is_file(), f
            assert "Till__checkout" in (out / "shop_caf" / "src" / "architecture.cpp").read_text()
            # a folder that holds something else is refused
            (out / "other").mkdir()
            (out / "other" / "notes.txt").write_text("mine")
            await pg.fill("#caf-dir", str(out / "other"))
            await pg.press("#caf-dir", "Enter")
            await pg.fill("#caf-new", "")
            await pg.click("#caf-ok")
            await pg.wait_for_function("document.getElementById('caf-result').classList.contains('error')", timeout=60000)
            assert "not empty" in await pg.inner_text("#caf-result")
            await pg.keyboard.press("Escape")
            shutil.rmtree(out)
            # the LaTeX of the compiled system: rendered; an action leads to its statement, a definition to
            # its component, a reference to its definition
            await pg.goto(f"http://127.0.0.1:{PORT}/?file=shop.orch&compile=1")
            await pg.wait_for_function("typeof ide !== 'undefined' && ide.compiled && ide.compiled.latex", timeout=600000)
            await pg.evaluate("ide.showTab('latex')")
            await pg.wait_for_timeout(800)
            assert await pg.locator("#view-latex .katex").count() > 5
            assert await pg.locator("#view-latex .katex-error").count() == 0
            act = pg.locator("#view-latex [data-line='30']").first
            await act.click()
            await pg.wait_for_timeout(500)
            assert await pg.evaluate("ide.currentFile.endsWith('shop.orch') && ide.editor.getPosition().lineNumber === 30")
            await pg.evaluate("ide.showTab('latex')")
            await pg.locator("#view-latex [data-def='Srv:Till']").first.click()
            await pg.wait_for_timeout(1500)
            assert await pg.evaluate("document.querySelector('#view-comp').classList.contains('active')")
            await shot("latex_component")
            await pg.evaluate("ide.showTab('latex')")
            await pg.locator("#view-latex [data-ref='Srv:Warehouse']").first.click()
            await pg.wait_for_timeout(300)
            await shot("latex")
            # no Christine module in shop: no Christine tab
            assert not await pg.locator('#tabs button[data-tab="christine"]').is_visible()
            # the clients' use cases: alice calls Till.checkout with items = 2 (each stays 2): the answer is 4
            await pg.evaluate("ide.showTab('runs')")
            await pg.select_option("#runs-clients .client-form[data-client='alice'] .client-fn", "Till.checkout")
            await pg.evaluate("""() => { const r = document.querySelector("#runs-clients .client-form[data-client='alice'] .client-arg input");
                                      r.value = 2; r.dispatchEvent(new Event('input')); }""")
            await pg.click("#runs-run")
            await pg.wait_for_function("ide.compiled && ide.compiled.deployed.intents.find(i => i.name === 'alice').data[0] === '2'", timeout=600000)
            alice = await pg.evaluate("ide.compiled.report.intents.find(i => i.intent === 'alice').outputs")
            assert alice == ["4"], alice
            await shot("clients")
            # unbounded parameters: a field, not a slider; the values kept as given; one out of its interval refused
            await pg.evaluate("""() => clientsForm.render({deployed: {services: [{name: "S", functions: [{name: "f", contract: [], params: [
                {name: "x", type: "INTEGER", lo: 0, hi: null, lo_open: false, hi_open: true, range: "[0, +∞)"},
                {name: "y", type: "DOUBLE"}]}]}], intents: [{name: "u", service: "S", function: "f", data: ["150", "-2.5"]}]}})""")
            kinds = await pg.evaluate("[...document.querySelectorAll('#runs-clients .client-arg input')].map(r => r.type + ':' + r.value)")
            assert kinds == ["number:150", "number:-2.5"], kinds
            assert await pg.evaluate("clientsForm.invalid()") == ""
            await pg.evaluate("() => { const r = document.querySelector('#runs-clients .client-arg input'); r.value = -1; r.dispatchEvent(new Event('input')); }")
            assert "x = -1 is not in [0, +∞)" in await pg.evaluate("clientsForm.invalid()")
            clientsForm_restored = await pg.evaluate("clientsForm.render(ide.compiled) || true")
            # the parametric automata of shop: one per function and client, drawn
            await pg.evaluate("ide.compiled = null; ide.compileNow()")
            await pg.wait_for_function("ide.compiled && ide.compiled.report", timeout=600000)
            await pg.evaluate("ide.showTab('parametric')")
            await pg.wait_for_timeout(1500)
            assert await pg.locator("#view-parametric .par-auto").count() == 4
            assert "Warehouse.take" in await pg.inner_text("#view-parametric")
            assert await pg.locator("#view-parametric .par-graph canvas").count() > 0
            await shot("parametric")
            # Christine: a module injected, compiled into the service; its tab; a module that does not check
            await pg.goto(f"http://127.0.0.1:{PORT}/?file=christine_injected/stats.orch&compile=1")
            await pg.wait_for_function("typeof ide !== 'undefined' && ide.compiled", timeout=600000)
            names = await pg.evaluate("ide.compiled.report.christine.map(f => f.name)")
            assert sorted(names) == ["Coq.beq_nat", "Coq.minus", "Stats.fact", "Stats.plus_0_r", "Stats.sum_upto"], names
            await pg.evaluate("ide.showTab('christine')")
            await pg.wait_for_timeout(1500)
            assert await pg.locator("#view-christine .chr-function").count() == 5
            await pg.evaluate("document.querySelector('#chr-compiled').closest('details').open = true")
            assert "private function" in await pg.inner_text("#chr-compiled")
            await shot("christine")
            # the prover (à la Matita): the injected module's script, stepped
            await pg.wait_for_function("prover.last && prover.script", timeout=20000)
            assert (await pg.evaluate("prover.script.uri.path")).endswith("Stats.christine")
            n = await pg.evaluate("prover.last.sentences.findIndex(s => s.text === 'reflexivity') + 1")  # after the base case
            await pg.evaluate(f"prover.run({n})")
            await pg.wait_for_function(f"prover.locked === {n}", timeout=20000)
            goals = await pg.inner_text("#chr-goals")
            assert "IHn" in goals and "Succ n" in goals, goals
            program = (await pg.inner_text("#chr-program")).replace("\xa0", " ")
            assert "while (k1 < n)" in program and "ih1 := …;" in program and "eq_refl" in program, program
            assert await pg.locator("#chr-program .chr-hole").count() == 1
            await shot("prover_goals")
            # a wrong tactic, written in the script: ▶ stops there with an error marker; fixed, it goes on
            await pg.evaluate("const m = prover.script, o = m.getValue().indexOf(' simpl. rewrite IHn'), p = m.getPositionAt(o + 1); "
                              "m.applyEdits([{range: new ide.monaco.Range(p.lineNumber, p.column, p.lineNumber, p.column + 5), text: 'discriminate'}]);")
            await pg.click("#chr-next")
            await pg.wait_for_function("prover.last && prover.last.error_at !== null", timeout=20000)
            marks = await pg.evaluate("ide.monaco.editor.getModelMarkers({owner: 'christine-prover'}).map(m => m.message)")
            assert marks and "does not apply" in marks[0], marks
            assert await pg.evaluate(f"prover.locked === {n}")
            await shot("prover_error")
            await pg.evaluate("const m = prover.script, o = m.getValue().indexOf('discriminate. rewrite'), p = m.getPositionAt(o); "
                              "m.applyEdits([{range: new ide.monaco.Range(p.lineNumber, p.column, p.lineNumber, p.column + 12), text: 'simpl'}]);")
            await pg.click("#chr-next")
            await pg.wait_for_function(f"prover.locked === {n} + 1 && prover.last.error_at === null", timeout=20000)
            assert await pg.evaluate("ide.monaco.editor.getModelMarkers({owner: 'christine-prover'}).length") == 0
            # to the end: the theorem closed, its proof a program with no hole
            await pg.click("#chr-end")
            await pg.wait_for_function("prover.last && prover.locked === prover.last.sentences.length", timeout=20000)
            browser = await pg.inner_text("#chr-browser")
            assert "✓plus_0_r" in browser.replace(" ", "") and "upto" in browser, browser
            await pg.evaluate("prover.show('s', prover.last.browser.findIndex(e => e.name === 'plus_0_r'))")
            assert "its proof, as a program" in (await pg.inner_text("#chr-entry")).lower()
            assert await pg.locator("#chr-program .chr-hole").count() == 0
            await shot("prover_closed")
            # an edit inside the locked region undoes down to it (as in Matita)
            await pg.evaluate("const m = prover.script, o = m.getValue().indexOf('Definition sum_upto'), p = m.getPositionAt(o); "
                              "m.applyEdits([{range: new ide.monaco.Range(p.lineNumber, p.column, p.lineNumber, p.column), text: '(* edited *) '}]);")
            await pg.wait_for_function("prover.locked < prover.last.sentences.length && prover.locked <= 3", timeout=20000)
            await pg.evaluate("prover.script.undo()")
            await pg.evaluate("ide.openFile(ide.absolute('christine_injected/Stats.christine'))")
            await pg.wait_for_timeout(500)
            assert await pg.evaluate("ide.editor.getModel().getLanguageId()") == "christine"
            await pg.evaluate("const m = ide.editor.getModel(); const l = m.getLinesContent().findIndex(x => x.includes('eq nat (plus n Zero) n.')) + 1; "
                              "const c = m.getLineContent(l).indexOf('n.') + 1; m.applyEdits([{range: new ide.monaco.Range(l, c, l, c + 1), text: '(Succ n)'}]);")
            await pg.evaluate("ide.compiled = null; ide.compileNow()")
            await pg.wait_for_function("ide.compiled", timeout=600000)
            assert any("does not check" in e for e in await pg.evaluate("ide.compiled.report.errors"))
            markers = await pg.evaluate("ide.monaco.editor.getModelMarkers({}).map(m => [m.resource.path.split('/').pop(), m.startLineNumber])")
            assert any(m[0] == "Stats.christine" for m in markers), markers
            await shot("christine_error")
            await pg.evaluate("ide.editor.getModel().undo()")
            assert not errors, errors
            await b.close()
    finally:
        server.terminate()
    print("ide test passed")


if __name__ == "__main__":
    shots = sys.argv[sys.argv.index("--shots") + 1] if "--shots" in sys.argv else None
    asyncio.run(main(shots))
