import combined as c
from pathlib import Path
import json,os,sys,subprocess as sp,time
out=c.out/'extensions'
out.mkdir(exist_ok=True)
c.build.out=out
c.build.env['LEAN_PATH']=str(out)+';'+c.build.env['LEAN_PATH']
os.chdir('Extensions')
for m in sys.argv[1:]:
 if m=='--audit':
  targets=['Golden.'+s for s in ('all_families','unrestricted_upper','compact_transfer','Sep.extreme_iff','Sep.hull_eq','Sep.spacing_iff','infinite_smaller','equality_all','coord_bij','coord_dist','closed_disk','param_iff','regular_card')]
  report=dict(targets=targets,sha256={p.name:c.digest(p) for p in Path('.').glob('*.lean')})
  import re
  checked={}
  for p in Path('.').glob('*.lean'):
   log=(out/(p.stem+'.log')).read_text(encoding='utf8')
   for name,ax in re.findall(r''''([^']+)' depends on axioms: \[([^\]]+)\]''',log):
    assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    checked[name]=ax
  assert all(t in checked for t in targets)
  report['axioms']=checked
  start=time.monotonic()
  export=out/'extra.jsonl'
  with export.open('wb') as f,(out/'export.log').open('wb') as err:
   sp.run([str(c.build.bin/'leanexport.exe'),'Metric','--',*targets],env=c.build.env,stdout=f,stderr=err,check=True)
  with (out/'replay.log').open('wb') as log:
   sp.run([str(c.build.bin/'leanchecker.exe'),'--silent','--from-export',str(export)],env=c.build.env,stdout=log,stderr=sp.STDOUT,check=True)
  report.update(replay='leanchecker --silent --from-export',exitCode=0,exportBytes=export.stat().st_size,verificationSeconds=round(time.monotonic()-start,2))
  (out/'audit.json').write_text(json.dumps(report,indent=2))
  print('Extensions replay OK',flush=True)
  export.unlink()
 else:
  if not c.build.build(m):sys.exit(1)

