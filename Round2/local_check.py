"""Rigidity at the regular pentagon, normalized triangle width = 1."""
import math, itertools, json, sys
from pathlib import Path
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Run without -O")
root=Path(__file__).parent
D=10**14
k=F(61803398874989,D)
d=F(85065080835204,D)
q=F(52573111211913,D)
# Validate absolute error <= 3/D by bracketing the algebraic expressions
e=F(1,D)
assert (k-e)**2+k-e < 1 < (k+e)**2+k+e
assert (d-e)**2*(2-k+e)<1<(d+e)**2*(2-k-e)
assert (q-3*e)**2*(2-k+e)<(k-e)**2 and (q+3*e)**2*(2-k-e)>(k+e)**2
S=2**24
P=[(-d,0),(0,-k),(d,0),(q,1),(-q,1)]
centers=[(-14271552,0),(0,-10368889),(14271552,0),(8820304,S),(-8820304,S)]
for point,center in zip(P,centers):
    assert all(abs(t*S-m)+3*e*S<2 for t,m in zip(point,center))
print("grid centers",centers)
V=[((-1,0,0,0,0,0,0),(0,)*7),
   ((0,1,0,0,0,0,0),(0,0,1,0,0,0,0)),
   ((1,0,0,0,0,0,0),(0,)*7),
   ((0,0,0,1,0,0,0),(0,0,0,0,1,0,0)),
   ((0,0,0,0,0,1,0),(0,0,0,0,0,0,1))]
# use signed distance times ideal base length, no radicals
def row(a,b,c,r,sgn):
    x,y=P[a];dx=P[b][0]-x;dy=P[b][1]-y
    return tuple(round(D*sgn*(dx*(w-(1-r)*u-r*v)-dy*(z-(1-r)*t-r*h))) for t,u,h,v,z,w in zip(*V[a],*V[b],*V[c]))
H=[];G=[]
for i in range(5):
    j=(i+1)%5;a=(i+3)%5
    H.append(row(i,j,a,F(1,2),-1))
    G.append([row(j,a,i,(1-k)/2,1),row(a,i,j,(1+k)/2,1)])
def matrices():
    for f in itertools.product(range(2),repeat=5):
        yield H+[g[u] for g,u in zip(G,f)]
file=root/'weights.json'
if 'generate' in sys.argv:
    import numpy as np
    from scipy.optimize import linprog
    out=[]
    for M in matrices():
        for i in range(7):
            for s in (-1,1):
                b=linprog(np.ones(10),A_eq=np.array(M).T/D,b_eq=s*np.eye(7)[i])
                assert b.success
                out.append([max(0,int(round(x*D))) for x in b.x])
    file.write_text(json.dumps(out,separators=(',',':')))
ys=iter(json.loads(file.read_text()))
gain=err=0
for M in matrices():
    for i in range(7):
        for s in (-1,1):
            y=next(ys)
            assert len(y)==10 and all(type(t)==int and t>=0 for t in y)
            gain=max(gain,sum(y))
            err=max(err,sum(abs(sum(t*g[j] for t,g in zip(y,M))-(s*D*D if j==i else 0)) for j in range(7))+100*7*sum(y))
assert list(ys)==[]
print("max sum ceiling",(gain+D-1)//D,"error upper bound",err/D**2)
assert err*1000<D*D and gain<100*D
print("PASS: 32 matrices, 448 signed coordinate bounds")

