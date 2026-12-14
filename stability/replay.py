"""Clean replay using Lean 4.36.0 and its standard library only."""
from pathlib import Path
import tempfile, os, shutil, subprocess, sys, time
root = Path(__file__).resolve().parent
os.chdir(root)
pinned = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
lean = os.environ.get('LEAN') or (str(pinned) if pinned.exists() else shutil.which('lean'))
if not lean: sys.exit('Install Lean 4.36.0, or point LEAN at the executable.')
version = subprocess.check_output([lean,'--version'],text=True)
print(version.strip(),flush=True)
if 'version 4.36.0,' not in version: sys.exit('Expected Lean 4.36.0.')
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix='stability-') as tmp:
    # Never load a workspace .olean file. Compile into an empty directory.
    env=dict(os.environ,LEAN_PATH=tmp)
    for name in Path('modules.txt').read_text().splitlines():
        print('Checking',name,flush=True)
        cmd=[lean,'--trust=0','-M','4096','-s','65536','-j2','-o',str(Path(tmp)/(name+'.olean')),name+'.lean']
        r=subprocess.run(cmd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.stdout: print(r.stdout,flush=True)
        if r.returncode or 'sorryAx' in r.stdout or 'uses `sorry`' in r.stdout:
            sys.exit('Failed at '+name)
    if "'Boundary.threshold' depends on axioms:" not in r.stdout: sys.exit('Missing dependency report.')
    if len(sys.argv)==2:
        # Optional clean copy for the Wolfram LeanLink check.
        dest=Path(sys.argv[1]).resolve()/'.lake/build/lib/lean'
        shutil.copytree(tmp,dest)
print('Clean replay passed in %.1f seconds.'%(time.monotonic()-start))
