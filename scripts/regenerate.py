"""Rebuild the finite tables in a temporary folder and compare them with MRCN/.
Lean checks the tables by itself, so no proof depends on these scripts.
Run from the root of the repository: python3 scripts/regenerate.py"""
import json,sys,subprocess,tempfile,shutil
from pathlib import Path
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    shutil.copytree('scripts',root/'scripts',ignore=shutil.ignore_patterns('__pycache__'))
    (root/'MRCN').mkdir()
    def run(name,*args):
        subprocess.run([sys.executable,'scripts/'+name+'.py',*args],cwd=root,
                       stdout=subprocess.DEVNULL,check=True)
    run('certificate','--output-dir','checked')
    if json.loads((root/'checked/verification.json').read_text())!=json.loads(Path('scripts/data.json').read_text()):
        raise SystemExit("source certificate data differs")
    print('The certificate reproduces scripts/data.json.')
    for name,mod in [('make_graph','Example'),('make_signs','SignData'),('make_obstruction','Obstruction')]:
        run(name)
        path=Path('MRCN')/(mod+'.lean')
        if path.read_bytes()!=(root/path).read_bytes():
            raise SystemExit('generator differs: '+str(path))
        print('Identical generated Lean source:',path)
