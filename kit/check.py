"""Check this edition using only Python's standard library and Lean 4.24.0."""
from pathlib import Path
import hashlib,os,re,shutil,subprocess,sys,tempfile
root=Path(__file__).resolve().parent
if not __debug__: raise SystemExit("Enable Python assertions")
def verify():
    rows=(root/'SHA256SUMS').read_text().splitlines()
    files={str(f.relative_to(root)) for f in root.rglob('*') if f.is_file() and f.name!='SHA256SUMS' and f.name!='.DS_Store'}
    for line in rows:
        h,n=line.split('  ',1)
        if n not in files or hashlib.sha256((root/n).read_bytes()).hexdigest()!=h:
            raise SystemExit('Content mismatch in '+n)
        files.remove(n)
    if files:raise SystemExit('Extra files in distribution. Use a clean extraction.')
    print('PASS',len(rows),'file hashes',flush=True)
verify()
checks=('lines','reader','filter_ids','partition','Unknown') if (root/'lines.py').exists() else ('three_labels','probes')
for cmd in checks:
    subprocess.run([sys.executable,'-IBS',str(root/(cmd+'.py'))],check=True)
if sys.argv[1:]==['--files']:sys.exit()
if sys.argv[1:]:raise SystemExit("Run without arguments for Lean, or with --files")
lean=shutil.which(os.environ.get('LEAN','lean'))
if not lean:raise SystemExit('Install Lean 4.24.0 separately')
lean=os.path.abspath(lean)
v=subprocess.check_output([lean,'--version'],text=True)
print(v,flush=True)
if not re.search(r'version 4\.24\.0\b',v):raise SystemExit('Use Lean 4.24.0')
names=(root/'order.txt').read_text().split()
assert len(set(names))==len(names) and set(names)=={f.stem for f in (root/'lean').glob('*.lean')}
with tempfile.TemporaryDirectory(prefix='Higgs reader ') as wd:
    for name in names:
        f=name+'.lean'
        body=(root/'lean'/f).read_text()
        assert not re.search(r'\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|implemented_by|run_cmd)\b',body),f
        shutil.copyfile(root/'lean'/f,Path(wd)/f)
        p=subprocess.run([lean,'-DwarningAsError=true','-o',name+'.olean',f],cwd=wd,env=dict(os.environ,LEAN_PATH=wd),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode or 'sorryAx' in p.stdout:
            print(p.stdout)
            raise SystemExit('Unexpected output in '+f)
        print('PASS',f,flush=True)
        if name in ('Filter','SingleChoice','Scope','Full','Chain','Fixed','Adaptive','Nonempty'):
            print(p.stdout.strip())
verify()
print('PASS fresh rebuild of',len(names),'selected Lean sources')
