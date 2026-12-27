"""Build and replay in a new source-only project directory, preserving the original audit."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile
base=Path(__file__).resolve().parent
files=['build.py','audit.py','stage.py','combined.py','verify60.py','extra.py','groups.json','lean-toolchain']
def sources():
 return [*files,*[f.name for f in sorted(base.glob('*.lean'))],
         *['Extensions/'+p.name for p in sorted((base/'Extensions').glob('*.lean'))]]
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
 if not __debug__:raise RuntimeError('Use normal Python without -O or PYTHONOPTIMIZE')
 ap=argparse.ArgumentParser()
 ap.add_argument('--main',action='store_true',help='finite disjoint theorem only')
 ap.add_argument('--resume',type=Path,help='continue from a previously created replay-* directory')
 ap.add_argument('--prepare-only',action='store_true')
 a=ap.parse_args()
 inputs=sources()
 if a.resume:
  work=a.resume.resolve()
  if work.parent!=base or not work.name.startswith('replay-'):raise ValueError('Unexpected run path')
 else:
  work=Path(tempfile.mkdtemp(dir=base,prefix='replay-'))
  (work/'Extensions').mkdir()
  for f in inputs:shutil.copyfile(base/f,work/f)
 print(work,flush=True)
 if any(sha(base/f)!=sha(work/f) for f in inputs):raise RuntimeError('Sources changed')
 if a.prepare_only:return
 env=dict(os.environ,TMP=str(work),TEMP=str(work),TMPDIR=str(work),PYTHONUTF8='1')
 def check_stage(log,*args):
  flag=work/(log+'.finished')
  if flag.exists():return
  print('Running',*args,flush=True)
  with (work/log).open('wb') as f:
   subprocess.run([sys.executable,'-B',*args],env=env,cwd=work,stdout=f,stderr=subprocess.STDOUT,check=True)
  flag.write_text('ok')
 check_stage('clean.log','audit.py')
 if a.main:return
 check_stage('stage.log','stage.py')
 check_stage('wmid.log','combined.py','WFit','Inside','WBand','WEdge','WGlobal','WShape','Vertices','Result60')
 check_stage('verify60.log','verify60.py')
 check_stage('extra.log','extra.py','Hull','Extension','Infinite','Metric','--audit')
 reports=list(work.glob('clean-*/audit.json'))+list(work.glob('clean-*/extensions/audit.json'))
 assert len(reports)==3
 for report in reports:
  data=json.loads(report.read_text(encoding='utf8'))
  assert data['exitCode']==0 and all(x in data['axioms'] for x in data['targets'])
  print(report,len(data['targets']),data['exportBytes'])
 print('All three replays succeeded.')
if __name__=='__main__':run()
