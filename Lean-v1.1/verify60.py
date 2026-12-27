import sys
sys.dont_write_bytecode=True
from combined import *
import re
start=time.monotonic()
original=json.loads((base/'audit.json').read_text())
stage=json.loads((out/'partial.json').read_text())
assert original['exitCode']==0
assert set(stage['done'])==set(stage['hashes'])
sh=original['sourceSHA256'].copy()
for name,h in stage['hashes'].items():
 if name+'.lean' in sh: assert sh[name+'.lean']==h
 sh[name+'.lean']=h
modules='WFit Inside WBand WEdge WGlobal WShape Vertices Result60'.split()
for n in modules:sh[n+'.lean']=(out/(n+'.verified')).read_text()
for n in ['stage.py','combined.py','verify60.py','groups.json']:sh[n]=digest(n)
assert all(digest(n)==h for n,h in sh.items())
assert {f.name for f in Path('.').glob('*.lean')}=={n for n in sh if n.endswith('.lean')}
names=['Golden.Sep.'+n for n in 'upper60 equality60 golden60 classify vertex_trans vertex_critical check_ok cycle_bad global'.split()]
checked={}
for n in modules+stage['done']:
 s=(out/(n+'.log')).read_text(encoding='utf8')
 assert not re.search(r'_native|sorryAx|ofReduceBool|trustCompiler|error:',s)
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
  assert set(ax.split(', '))<= {'propext','Classical.choice','Quot.sound'}
  checked[name]=ax
assert all(n in checked for n in names)
report=dict(lean=original['lean'],base=base.name,sourceSHA256=sh,axioms=checked,targets=names,modules=modules,stageSeconds=stage['seconds'])
def save():(out/'audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
save()
print('VERIFIED SOURCE AND AXIOMS',len(sh),len(checked),flush=True)
export=out/'full.jsonl'
with export.open('wb') as f,(out/'export.log').open('wb') as err:
 sp.run([str(build.bin/'leanexport.exe'),'Result60','--',*names],env=build.env,stdout=f,stderr=err,check=True)
print('EXPORT',export.stat().st_size,time.monotonic()-start,flush=True)
with (out/'replay.log').open('wb') as log:
 sp.run([str(build.bin/'leanchecker.exe'),'--silent','--from-export',str(export)],env=build.env,stdout=log,stderr=sp.STDOUT,check=True)
assert all(digest(n)==h for n,h in sh.items())
report.update(replay='leanchecker --silent --from-export',exitCode=0,exportBytes=export.stat().st_size,verificationSeconds=round(time.monotonic()-start,2))
save()
print('REPLAY OK',flush=True)
export.unlink()
