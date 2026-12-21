"""Replay remaining Lean kernel computations from the archive.

First run the archive's check.py. Run this under the same lake env.
The --batch option selects a group of frames. The default includes the
final composition. Successful compilations are recorded by source and
output digest, so an interruption does not invalidate completed groups.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
import argparse, json, os, subprocess
import replay_family as gen

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--jobs',type=int,default=1)
parser.add_argument('--batch',type=int,choices=range(13))
args = parser.parse_args()
if args.jobs < 1:
    parser.error('jobs must be positive')
old = os.environ.get('LEAN_PATH','').split(os.pathsep)
os.environ['LEAN_PATH'] = os.pathsep.join([str(root)] + [str(Path(p).resolve()) for p in old if p])
os.chdir(root)
for line in Path('SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest, name = line.split('  ',1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise RuntimeError('Archive file has changed: '+name)
if not all(Path(n+'.olean').is_file() for n in ['FamilyClosure','MixedClosure','SpeedCache']):
    raise RuntimeError('Run the bundled check.py first in the same Lean environment')
version = subprocess.check_output(['lean','--version'],text=True)
identity = sha256(Path('SHA256SUMS').read_bytes()+version.encode()).hexdigest()
audit = root/'kernel-progress'
audit.mkdir(exist_ok=True)

def compile_module(name):
    src, obj = Path(name+'.lean'), Path(name+'.olean')
    stamp = audit/(name+'.json')
    digest = sha256(src.read_bytes()).hexdigest()
    def signature():
        return [identity,digest,sha256(obj.read_bytes()).hexdigest()]
    if stamp.exists() and obj.exists() and json.loads(stamp.read_text()) == signature():
        print(name, 'already verified',flush=True)
        return
    print('Checking',name,flush=True)
    with (audit/(name+'.log')).open('w',encoding='utf8') as log:
        subprocess.run(['lean','-j1','-o',str(obj),str(src)],check=True,stdout=log,stderr=subprocess.STDOUT)
    temp = stamp.with_suffix('.tmp')
    temp.write_text(json.dumps(signature()))
    temp.replace(stamp)
    print('Verified',name,flush=True)

def replay(pair):
    compile_module(gen.family(*pair))

if __name__=='__main__':
    batches = range(13) if args.batch is None else [args.batch]
    for b in batches:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for _ in pool.map(replay,gen.groups(b)):
                pass
        gen.close_batch(b)
        compile_module(f'Closed{b:02}')
    if args.batch is None:
        gen.final()
        compile_module('SixPoint')
        print((audit/'SixPoint.log').read_text(encoding='utf8'))
        if Path('Exclusion.lean').exists():
            compile_module('Exclusion')
            print((audit/'Exclusion.log').read_text(encoding='utf8'))
