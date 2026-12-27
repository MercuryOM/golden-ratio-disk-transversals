"""Independent rational enclosures. No imports of either round's Python code."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
import json, hashlib
if not __debug__: raise RuntimeError("need assertions")
root=Path(__file__).resolve().parent.parent
src=root/'Round2'
for line in (src/'SHA256.txt').read_text(encoding='utf-8-sig').splitlines():
    h,f=line.split()
    assert hashlib.sha256((src/f).read_bytes()).hexdigest().upper()==h
print('Round2 manifest OK')
class Iv:
    def __init__(self,x,y=None):
        self.l=F(x); self.u=F(x if y is None else y)
        assert self.l<=self.u
    def __add__(x,y):
        y=iv(y); return Iv(x.l+y.l,x.u+y.u)
    __radd__=__add__
    def __neg__(x): return Iv(-x.u,-x.l)
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,y):
        y=iv(y); vals=[a*b for a in (x.l,x.u) for b in (y.l,y.u)]
        return Iv(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y);assert y.l>0
        return x*Iv(1/y.u,1/y.l)
    def ab(x):return max(abs(x.l),abs(x.u))
def iv(z):return z if isinstance(z,Iv) else Iv(z)
def sqrt(z):
    z=iv(z);t=10**25
    return Iv(F(isqrt(int(z.l*t*t)),t),F(1+isqrt(int(z.u*t*t)),t))
phi=(1+sqrt(5))/2
k=phi-1
assert phi.l>F(1618033,10**6) and phi.u+1<F(262,100)
# diameter bounds, square inequalities avoiding roundoff
u=F(1573,1000);v=u-1;h=F(133,100)
assert phi.l*u*u>4 and k.u+k.u**2*u**2<F(1251,1000)**2
assert (phi.l*h)**2>max((h+v)**2+1,v*v+4) and phi.l*h>v
assert F(2581,1000)<1+phi.l
S0=F(1862,1000)
E=2+S0-S0**2/2
assert k.u**2*(E+F(138,1000)**2/4+F(138,1000)**2/F(862,1000))<1
assert k.u**2*E**2-S0**2/2<-F(3,1000)
t=F(84,100)
assert k.u*(1+1/t-t)-t<-F(5,1000)
print('diameter and auxiliary Round1 margins OK')
# P independently from side = 2 / sqrt(2+phi), diagonal = phi * side
side=2*iv(1)/sqrt(2+phi)
d=side*phi/2
q=side/2
P=[(-d,Iv(0)),(Iv(0),-k),(d,Iv(0)),(q,Iv(1)),(-q,Iv(1))]
for S,a,b,c,r in [(2**24,14271552,10368889,8820304,8000),(2**20,891972,648056,551269,500)]:
    err=max((d*S-a).ab(),(k*S-b).ab(),(q*S-c).ab())
    assert err<2 and 2000*(r+err)<S
    print('S',S,'offset <',int(err*1000000+1)/1e6,'grid units')
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def width3(a,b,c):
    v,w,u=sub(b,a),sub(c,a),sub(c,b)
    yy=[dot(e,e) for e in (v,w,u)]
    return det(v,w)*det(v,w)/Iv(max(y.l for y in yy),max(y.u for y in yy))
def mid(a,b):return tuple((x+y)/2 for x,y in zip(a,b))
# counterexample to adding all boundary points without a T(3) hypothesis
R,T=mid(P[1],P[2]),mid(P[3],P[4])
assert width3(P[0],R,T).l>1
for z in [R,T]:
    assert all(width3(z,a,b).u<1+F(1,10**20) for a,b in combinations(P,2))
print('two boundary midpoints + opposite vertex: squared min height > 1.24')
assert width3(P[0],R,T).l>F(124,100)
# Differentiate oriented area and length separately, no foot coefficients.
def row(i,j,t,H,sign):
    e=sub(P[j],P[i]);f=sub(P[t],P[i]); l=sqrt(dot(e,e))
    assert l.l>1 and det(e,f).l>0 and (det(e,f)/l-H).ab()<F(1,10**21)
    z=[]
    for col in range(7):
        m=[int(h==col) for h in range(7)]
        v=[(-m[0],0),(m[1],m[2]),(m[0],0),(m[3],m[4]),(m[5],m[6])]
        de=sub(v[j],v[i]);df=sub(v[t],v[i])
        z.append(sign*(det(de,f)+det(e,df)-H*dot(e,de)/l))
    return z
H=[];T=[]
for i in range(5):
    j,t=(i+1)%5,(i+3)%5
    H.append(row(i,j,t,phi,-1))
    T.append((row(j,t,i,1,1),row(t,i,j,1,1)))
    e=sub(P[j],P[i])
    for h in [(i+2)%5,(i+4)%5]:
        assert (det(e,sub(P[h],P[i]))/sqrt(dot(e,e))-1).ab()<F(1,10**21)
U=10**14
weights=json.loads((src/'weights.json').read_text())
assert len(weights)==448
peak=res=count=0
for opts in product(*T):
    M=H+list(opts)
    for col,sign in product(range(7),(-1,1)):
        y=weights[count];count+=1
        assert len(y)==10 and all(type(a)==int and a>=0 for a in y)
        peak=max(peak,sum(y))
        res=max(res,sum((sum(a*m[h] for a,m in zip(y,M))-sign*U*(col==h)).ab() for h in range(7))/U)
assert res<F(1,10**11) and peak<8*U and 16*8*F(1,2000)<1-res
print(count,'direct gradients: max weight sum',F(peak,U),'residual <', F(int(res*10**17)+1,10**17))
print('PASS')
