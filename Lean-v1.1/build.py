from pathlib import Path
import os,sys,re,subprocess,time,concurrent.futures,tempfile
root=Path(__file__).resolve().parent
os.chdir(root)
home=Path.home()
bin=home/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin'
pkgs=Path(os.environ.get('GOLD_PACKAGES',Path(__file__).resolve().parent/'.lake/packages'))
out=Path(tempfile.mkdtemp(prefix="clean-",dir=root)) if '--clean' in sys.argv else root
env=dict(os.environ,PATH=str(bin)+';'+os.environ['PATH'],PYTHONUTF8='1',LEAN_PATH=';'.join([str(out)]+[str(p/'.lake/build/lib/lean') for p in pkgs.iterdir() if p.is_dir()]),TEMP=str(out),TMP=str(out),TMPDIR=str(out))
def build(n):
 assert re.fullmatch('[a-zA-Z0-9_]+',n)
 src=Path(n+'.lean').read_text(encoding='utf8')
 if re.search(r'\b(sorry|admit|axiom|bv_decide|native_decide|unsafe|run_cmd|elab|extern|implemented_by|opaque)\b|#(eval|exit)|skipKernelTC',src): raise ValueError(n)
 t=time.monotonic()
 log=out/(n+'.log')
 with log.open('wb') as f:
  rc=subprocess.call([str(bin/'lean.exe'),'-j2','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false','-o',str(out/(n+'.olean')),n+'.lean'],stdout=f,stderr=subprocess.STDOUT,env=env)
 s=log.read_text(encoding='utf8')
 bad=rc or bool(re.search('_native|sorryAx|ofReduceBool|trustCompiler|error:',s))
 print(n,rc,round(time.monotonic()-t,2),s[:6500] if bad else s[-600:],flush=True)
 return not bad
if __name__=='__main__':
 print(out,flush=True)
 with concurrent.futures.ThreadPoolExecutor(3) as pool:
  for group in sys.argv[1:]:
   if group!='--clean' and not all(pool.map(build,group.split(','))):sys.exit(1)

