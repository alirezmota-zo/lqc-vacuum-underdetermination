#!/usr/bin/env python3
"""Rebuild only this article's modules in a fresh temporary directory, offline."""
import argparse, json, os, re, shutil, subprocess, tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
src = root / 'Lean'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--packages', type=Path, required=True,
                    help='Existing Lake packages directory containing built mathlib and its dependencies')
parser.add_argument('--lean', default='lean', help='Lean 4.37.1 executable')
args = parser.parse_args()
lean = shutil.which(args.lean)
if not lean:
    raise SystemExit('Lean executable missing')
version = subprocess.check_output([lean, '--version'], text=True).strip()
print(version, flush=True)
if 'version 4.37.1,' not in version:
    raise SystemExit('Expected Lean 4.37.1')
paths = []
for name, rev in json.loads((root / 'dependencies.json').read_text()).items():
    pkg = (args.packages / name).resolve()
    if (pkg / '.git').exists():
        actual = subprocess.check_output(['git', '-C', str(pkg), 'rev-parse', 'HEAD'],
                                         text=True).strip()
        if actual != rev:
            raise SystemExit('Unexpected checkout revision for ' + name)
    else:
        print('No Git metadata for', name, '— independently check revision', rev)
    path = pkg / '.lake/build/lib/lean'
    if path.is_dir():
        paths.append(str(path))
    print(name, rev, flush=True)
audit = (src / 'Audit.lean').read_text()
modules = re.findall(r'^import (\w+)$', audit, re.M)
targets = re.findall(r'^#print axioms (\S+)$', audit, re.M)
declared = []
for m in modules:
    s = (src / (m + '.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', s):
        raise SystemExit('Forbidden token in ' + m)
    declared.extend('PC1786.'+m+'.'+u for u in re.findall(r'^theorem ([^ (\n{]+)',s,re.M))
if declared != targets or set(modules + ['Audit']) != {p.stem for p in src.glob('*.lean')}:
    raise SystemExit('Audit inventory mismatch')
with tempfile.TemporaryDirectory(prefix='pc1786-') as tmp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp]+paths), LEAN_NUM_THREADS='1')
    for m in modules + ['Audit']:
        print('Checking',m,flush=True)
        proc = subprocess.run([lean,'-j1','-o',str(Path(tmp)/(m+'.olean')),m+'.lean'],
                              cwd=src,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.stdout:
            print(proc.stdout,end='',flush=True)
        if proc.returncode or 'warning:' in proc.stdout or 'error:' in proc.stdout:
            raise SystemExit('Check failed in '+m)
    allowed = {'propext','Classical.choice','Quot.sound'}
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",proc.stdout)
    clear = re.findall(r"'([^']+)' does not depend on any axioms",proc.stdout)
    if sorted([n for n,_ in matches]+clear) != sorted(targets):
        raise SystemExit('Incomplete axiom report')
    for n,items in matches:
        if not {x.strip() for x in items.split(',')} <= allowed:
            raise SystemExit('Unexpected axiom in '+n)
print('PASS |',len(modules),'proof modules |',len(targets),'named theorems | standard axioms only')
