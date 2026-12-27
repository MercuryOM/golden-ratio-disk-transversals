import sys,os,hashlib,time,json,pathlib,concurrent.futures as cf
from pathlib import Path
sys.dont_write_bytecode=True
sys.argv.append('--clean')
import build
out=build.out
print(out,flush=True)
deps=json.loads(Path('groups.json').read_text())
modules=['Scalar','Grid','WGrid']+list(deps)
def src():
 return {n:hashlib.sha256(Path(n+'.lean').read_bytes()).hexdigest() for n in modules}
start=time.monotonic()
sh=src()
def save(done):
 (out/'partial.json').write_text(json.dumps(dict(hashes=sh,done=sorted(done),seconds=time.monotonic()-start),indent=1))
save([])
for m in modules[:3]:assert build.build(m)
done=set(modules[:3]);running={}
with cf.ThreadPoolExecutor(6) as pool:
 while len(done)<len(modules):
  for m in sorted(deps,key=lambda n:-Path(n+'.lean').stat().st_size):
   if len(running)>=6:break
   if m not in running and m not in done and set(deps[m])<=done:running[m]=pool.submit(build.build,m)
  assert running
  for m in list(running):
   if running[m].done():
    if not running.pop(m).result():sys.exit(1)
    done.add(m);save(done)
  time.sleep(.4)
assert src()==sh
print('STAGE OK',time.monotonic()-start,flush=True)
