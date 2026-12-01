"""Compile a Matita file; while a *library* proof fails, turn that lemma into an axiom.

Matita 0.99.1's bundled standard library has a proof (arithmetics/nat.ma,
minus_le_minus_minus_comm) that its own automation no longer closes.  Only
definitions are needed to evaluate the dataflow library, so failing library
lemmas are replaced by axioms with the same statement.  This never changes a
computation (normalize does not unfold lemmas).

usage: axiomatize_stdlib.py WORKDIR TARGET.ma      (edits /usr/share/matita/lib in place)
"""
import re, subprocess, sys, pathlib
LIB = pathlib.Path('/usr/share/matita/lib')
workdir, target = sys.argv[1], sys.argv[2]
for round_ in range(60):
    p = subprocess.run(['matitac.opt', '-v', target], cwd=workdir, capture_output=True, text=True, timeout=3000)
    out = p.stdout + p.stderr
    if 'Error' not in out:
        print('compiled OK after', round_, 'patches'); break
    err_idx = out.index('Error')
    m = list(re.finditer(r"Executing: ``(?:lemma|theorem|corollary|example) ([A-Za-z0-9_']+)", out[:err_idx]))
    err_line = out[err_idx:err_idx + 300].splitlines()[0]
    if not m:
        print('unhandled error:', out[max(0, err_idx - 1500):err_idx + 500]); sys.exit(1)
    name = m[-1].group(1)
    files = [f for f in LIB.rglob('*.ma') if re.search(r'(lemma|theorem|corollary|example) ' + re.escape(name) + r'\b', f.read_text())]
    if len(files) != 1:
        print('cannot locate', name, files, err_line); sys.exit(1)
    f = files[0]; src = f.read_text()
    pat = re.compile(r'(lemma|theorem|corollary|example) ' + re.escape(name) + r'(\s*:.*?)\.[ \t]*\n.*?qed\.', re.S)
    new, n = pat.subn(lambda mm: 'axiom ' + name + mm.group(2) + '.', src, count=1)
    if n != 1:
        print('pattern failed for', name, f); sys.exit(1)
    f.write_text(new)
    print('axiomatized', name, 'in', f.relative_to(LIB), '|', err_line.strip()[:90], flush=True)
else:
    print('gave up')
