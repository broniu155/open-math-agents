"""Replay the first 151 negative frame checks after check_support.py.
Use --generate-only to compare all sources without invoking Lean.
Use --parent-only after the full run and check_hits.py --parent-only.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
old = os.environ.get('LEAN_PATH', '').split(os.pathsep)
os.environ['LEAN_PATH'] = os.pathsep.join(
    [str(root), str(root/'upstream')] + [str(Path(v).resolve()) for v in old if v])
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument('--generate-only', action='store_true')
mode.add_argument('--parent-only', action='store_true')
args = parser.parse_args()


def hashes(file):
    return {p:d for d,p in (line.split('  ',1)
            for line in Path(file).read_text(encoding='utf8').splitlines())}


def check(module):
    subprocess.run(['lean', '-j1', '-o', module+'.olean', module+'.lean'],check=True)


for name, expected in hashes('SUPPORT-SHA256SUMS').items():
    if sha256(Path(name).read_bytes()).hexdigest() != expected:
        raise ValueError('Modified support file: '+name)
if args.parent_only:
    check('negative27/Result')
    check('cover28/Result')
else:
    blocks = hashes('negative27/BLOCK-SHA256SUMS')
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        subprocess.run([sys.executable,'generation/negative.py',
                        'generation/nextbranches/covers.txt',tmp,
                        *[Path(name).stem[1:] for name in blocks]],check=True,stdout=subprocess.DEVNULL)
        made = {p.name:sha256(p.read_bytes()).hexdigest() for p in Path(tmp).glob('*.lean')}
        if made != blocks:
            raise ValueError('Generated frame blocks differ from the checked source')
        print('Reproduced',len(blocks),'blocks',flush=True)
        if not args.generate_only:
            for name in blocks:
                dest = root/'negative27'/name
                if dest.exists():
                    if sha256(dest.read_bytes()).hexdigest() != blocks[name]:
                        raise ValueError('Refusing to replace changed file '+name)
                else:
                    dest.write_bytes((Path(tmp)/name).read_bytes())
                check('negative27/'+dest.stem)



            check('cover28/Example')
