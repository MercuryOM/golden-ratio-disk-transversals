import os,sys,json,hashlib,time,subprocess as sp
from pathlib import Path
import build
out=Path('stage.log').read_text(encoding='utf-8-sig').splitlines()[0].strip()
base=Path('clean.log').read_text(encoding='utf-8-sig').splitlines()[0].strip().split('Clean: ')[-1]
out=Path(out);base=Path(base)
assert out.parent==base.parent==build.root
assert (base/'audit.json').is_file() and (out/'partial.json').is_file()
build.out=out
build.env.update(LEAN_PATH=str(out)+';'+str(base)+';'+build.env['LEAN_PATH'].split(';',1)[1],TMP=str(out),TEMP=str(out),TMPDIR=str(out))
def digest(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def compile(m):
 report=out/(m+'.verified')
 h=digest(m+'.lean')
 if not build.build(m):sys.exit(1)
 assert h==digest(m+'.lean')
 report.write_text(h)
if __name__=='__main__':
 for m in sys.argv[1:]:compile(m)

