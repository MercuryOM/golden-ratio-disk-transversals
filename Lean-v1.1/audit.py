import sys,pathlib,subprocess as sp,json,hashlib,time,re,os
sys.dont_write_bytecode=True
sys.argv.append('--clean')
import build
from concurrent.futures import ThreadPoolExecutor
out=build.out
print("Clean:",out,flush=True)
modules='Scalar Grid Geometry Fit Band Edge Global Rows0 Rows1 Rows2 Rigid Shape Unique Disks Frame Normalize Upper Support Example Result'.split()+['Cert'+str(i) for i in range(13)]
targets='golden_ratio attained equality upper upper_gap classify trans_strip line_hit apart_iff three_area area_three regular_valid regular_wide lengths Frame.wide Frame.tri unique Rigid.rigidity Cert.check_ok Cert.global'.split()
names=['Golden.'+x for x in targets]
def hashes():
 return {n:hashlib.sha256(pathlib.Path(n).read_bytes()).hexdigest() for n in sorted([m+'.lean' for m in modules]+['build.py','audit.py','lean-toolchain'])}
def need(m):
 return set(re.findall(r'^import (\w+)',pathlib.Path(m+'.lean').read_text(encoding='utf8'),flags=re.M))&set(modules)
src=hashes()
start=time.monotonic()
lean=sp.check_output([str(build.bin/'lean.exe'),'--version'],env=build.env).decode().strip()
done=set()
running={}
with ThreadPoolExecutor(4) as pool:
 while len(done)<len(modules):
  for m in ['Cert11','Cert10']+modules:
   if len(running)>=4:break
   if m not in running and m not in done and need(m)<=done:running[m]=pool.submit(build.build,m)
  assert running
  for m in list(running):
   if running[m].done():
    if not running.pop(m).result():sys.exit(1)
    done.add(m)
  time.sleep(.1)
assert src==hashes()
checked={}
for m in modules:
 s=(out/(m+'.log')).read_text(encoding='utf8')
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
  assert set(ax.split(', '))<= {'propext','Classical.choice','Quot.sound'}
  checked[name]=ax
assert all(x in checked for x in names)
report=dict(lean=lean,modules=modules,sourceSHA256=src,seconds=round(time.monotonic()-start,2),axioms=checked,targets=names)
def save():
 (out/'audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
save()
print('CLEAN OK',len(modules),len(checked),flush=True)
export=out/'proof.jsonl'
with export.open('wb') as f,(out/'export.log').open('wb') as err:
 sp.run([str(build.bin/'leanexport.exe'),'Result','--',*names],env=build.env,stdout=f,stderr=err,check=True)
print("export",export.stat().st_size,flush=True)
with (out/'replay.log').open('wb') as log:
 sp.run([str(build.bin/'leanchecker.exe'),'--silent','--from-export',str(export)],env=build.env,stdout=log,stderr=sp.STDOUT,check=True)
report.update(replay='leanchecker --silent --from-export',exitCode=0,exportBytes=export.stat().st_size,totalSeconds=round(time.monotonic()-start,2))
save()
print("REPLAY OK",flush=True)
export.unlink()
