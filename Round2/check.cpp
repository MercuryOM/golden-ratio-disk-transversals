#include<bits/stdc++.h>
using namespace std;
using ll=long long;
using W=__int128;
constexpr int S=1<<24;
struct P{int x,y;P operator-(P b)const{return{x-b.x,y-b.y};}};
ll sq(ll x){return x*x;}
ll dot(P a,P b){return ll(a.x)*b.x+ll(a.y)*b.y;}
ll det(P a,P b){return ll(a.x)*b.y-ll(a.y)*b.x;}
ll norm(P a){return dot(a,a);}
struct R{
 int l,r,b,t;
 P pt(int i) const{return {i&1?r:l,i&2?t:b};}
 int w()const{return max(r-l,t-b);}
 bool bad()const{return r<l||t<b;}
 ll hi(P n)const{return dot(n,{n.x>=0?r:l,n.y>=0?t:b});}
 void add(R a){l=min(l,a.l);r=max(r,a.r);b=min(b,a.b);t=max(t,a.t);}
 void clip(R a){l=max(l,a.l);r=min(r,a.r);b=max(b,a.b);t=min(t,a.t);}
};
const R nil{3*S,-3*S,3*S,-3*S};
using V=vector<R>;
ll mind(R a,R b){return sq(max({0,a.l-b.r,b.l-a.r}))+sq(max({0,a.b-b.t,b.b-a.t}));}
ll maxd(R a,R b){return max(sq(a.l-b.r),sq(a.r-b.l))+max(sq(a.b-b.t),sq(a.t-b.b));}
int sign(P a,P b,P c){
 P u=a-c,v=b-c;
 ll z=det(u,v);
 if(abs(z)<=S*1LL*S)return 0;
 return W(z)*z>W(S)*S*max({norm(u),norm(v),norm(a-b)})?(z>0?1:-1):0;
}
bool forbid(R a,R b,R c){
 if(maxd(a,b)<=sq(S)||maxd(b,c)<=sq(S)||maxd(a,c)<=sq(S))return false;
 int t=sign(a.pt(0),b.pt(0),c.pt(0));if(!t)return false;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int h=0;h<4;h++)
 if(sign(a.pt(i),b.pt(j),c.pt(h))!=t)return false;
 return true;
}
bool ok(const V& A,R x,int k){
 ll D=sq(2*A[1].r);
 for(int i=0;i<k;i++){
 if(mind(A[i],x)>D)return false;
 if(maxd(A[i],x)<=sq(S))continue;
 for(int j=0;j<i;j++)if(forbid(A[i],A[j],x))return false;
 }
 return true;
}
vector<P> ns;
vector<ll> mw;
constexpr int ndir=30,target=1618033;
void init(){
 const P normals[]={
   {65536,0},
   {65177,6850},
   {64104,13626},
   {62328,20252},
   {59870,26656},
   {56756,32768},
   {53020,38521},
   {48703,43852},
   {43852,48703},
   {38521,53020},
   {32768,56756},
   {26656,59870},
   {20252,62328},
   {13626,64104},
   {6850,65177},
   {0,65536},
   {-6850,65177},
   {-13626,64104},
   {-20252,62328},
   {-26656,59870},
   {-32768,56756},
   {-38521,53020},
   {-43852,48703},
   {-48703,43852},
   {-53020,38521},
   {-56756,32768},
   {-59870,26656},
   {-62328,20252},
   {-64104,13626},
   {-65177,6850}
 };
 for(P n:normals){
   ll l=0,r=2LL*S*65537;
   while(r-l>1){
      ll h=(l+r)/2;
      if(W(h)*h*1000000000000LL<=W(S)*S*sq(target)*norm(n))l=h;
      else r=h;
   }
   ns.push_back(n); ns.push_back({-n.x,-n.y});
   mw.push_back(l);mw.push_back(l);
 }
}
pair<R,R> cut(R x,int d){
 R a=x,b=x;
 if(!d)a.r=b.l=(x.l+x.r)/2;else a.t=b.b=(x.b+x.t)/2;
 return {a,b};
}


constexpr int sep=3*S/5; V A;
ll D2;
bool pairOK(R a,R b){
 if((mind(a,b)>0&&maxd(a,b)<sq(sep))||mind(a,b)>D2)return false;
 if(maxd(a,b)<=sq(S))return true;
 for(auto x:A)if(forbid(x,a,b))return false;
 return true;
}

ll filters=0;
// Only boxes carrying support points in the 60 signed directions must survive.
// A point of the family may support more than one direction.
bool filter(V& v){
 ++filters;int n=v.size();if(!n)return false;
 vector<vector<pair<ll,int>>> Q(2*ndir);
 vector<char> del(n);
 vector<int> memo(n);
 vector<ll> H(2*ndir,-LLONG_MAX);
 for(int i=0;i<2*ndir;i++){
 for(auto a:A)H[i]=max(H[i],-a.hi(ns[i^1]));
 for(int j=0;j<n;j++){
 ll s=v[j].hi(ns[i]);if(s>=H[i])Q[i].push_back({s,j});
 }
 sort(Q[i].begin(),Q[i].end(),greater<>());
 if(Q[i].empty())return false;
 }
 vector<int> order(ndir);iota(order.begin(),order.end(),0);
 auto bound=[&](int i){return Q[2*i].front().first+Q[2*i+1].front().first-mw[i*2];};
 for(int k=0;k<8;k++){
 int lost=0;
 sort(order.begin(),order.end(),[&](int a,int b){return bound(a)<bound(b);});
 if(bound(order.front())<=0)return false;
 // test only cells on the outer envelope in at least one direction
 vector<int> test;
 vector<char> seen(n);
 for(int i:order)for(int j:{2*i,2*i+1}){
 int t=0;
 for(auto [p,a]:Q[j]){
 if(p+Q[j^1][0].first<=mw[j]||++t>10)break;
 if(!seen[a])test.push_back(a),seen[a]=1;
 }
 }
 for(int a:test){
 bool ok=true;
 int id=1+a+n*k;
 for(int i:order){
 ll z=0;
 for(int j:{2*i,2*i+1}){
 bool hit=false;
 for(auto [p,b]:Q[j])if(!del[b]&&memo[b]!=-id){
 if(memo[b]!=id&&!pairOK(v[a],v[b])){memo[b]=-id;continue;}
 memo[b]=id;hit=true;z+=p;break;
 }
 if(!hit){ok=false;break;}
 }
 if(z<=mw[i*2]){ok=false;break;}
 }
 if(!ok)del[a]=1,lost++;
 }
 if(!lost)break;
 for(auto& q:Q){
 erase_if(q,[&](auto p){return del[p.second];});if(q.empty())return false;
 }
 }
 vector<char> seen(n);
 for(int i=0;i<2*ndir;i++){
 if(bound(i/2)<=0)return false;
 for(auto [p,a]:Q[i]){if(p+Q[i^1][0].first<=mw[i])break;seen[a]=1;}
 }
 V w;for(int j=0;j<n;j++)if(seen[j])w.push_back(v[j]);
 swap(v,w);return !v.empty();
}

bool narrow(V a){
 for(int i=0;i<2*ndir;i+=2){
 ll u=-LLONG_MAX,v=u;for(auto t:a){u=max(u,t.hi(ns[i]));v=max(v,t.hi(ns[i+1]));}
 if(u+v<=mw[i])return true;
 }
 return false;
}
// Return false only if no further extreme point is possible.
bool more(R u,const V& a,int depth){
 for(auto t:a)if(maxd(t,u)<sq(sep)||mind(t,u)>D2)return false;
 for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(forbid(a[i],a[j],u))return false;
 bool inside=true;
 for(int i=0;i<5&&inside;i++)for(int j=0;j<4&&inside;j++)for(int k=0;k<4;k++){
 P p=a[i].pt(j),v=a[(i+1)%5].pt(k)-p;
 if(-u.hi({v.y,-v.x})<det(v,p)){inside=false;break;}
 }
 if(inside)return false;
 if(!depth)return true;
 auto [b,c]=cut(u,u.t-u.b>u.r-u.l);
 return more(b,a,depth-1)||more(c,a,depth-1);
}


ll work=0,nearby=0;
int maxdepth=0;
using Z=array<R,5>;
bool small(Z& a){
 constexpr int x[]={-14271552,0,14271552,8820304,-8820304};
 constexpr int y[]={0,-10368889,0,S,S};
 for(int i=0;i<5;i++)
    if(a[i].l<x[i]-8000||a[i].r>x[i]+8000||a[i].b<y[i]-8000||a[i].t>y[i]+8000)return false;
 return true;
}
bool thin(R a,R b,R c){
 // upper bound on positive height by tangent underestimate of length
 P n={b.l+b.r-a.l-a.r,b.b+b.t-a.b-a.t};if(norm(n)==0||mind(a,b)==0)return false;
 ll v=0;
 // construct a certified dyadic lower supporting linear form.
 const W bound=W(65536)*65536*S*S*sq(target);
 for(ll step=1LL<<40;step;step/=2){
    ll u=v+step;
    if(W(u)*u<=bound/(W(norm(n))*1000000000000LL))v=u;
 }
 if(!v)return false;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
 P p=a.pt(i),u=b.pt(j)-p;
 if(W(c.hi({-u.y,u.x})-det(u,p))*65536>W(v)*dot(n,u))return false;
 }
 return true;
}
bool solve5(Z a,int dep){
 if(++work>50000000)return false;
 maxdepth=max(dep,maxdepth);
 if(a[3].r<a[4].l||a[3].b>a[4].t||a[4].t-a[1].b<=ll(S)*1618033/1000000)return true;
 for(int i=0;i<5;i++){
 int j=(i+1)%5,h=(i+2)%5;
 if(mind(a[i],a[h])>sq(2*a[2].r)||mind(a[i],a[j])>sq(2*a[2].r))return true;
 if(forbid(a[i],a[j],a[h]))return true;
 if(a[i].w()>S/100||a[h].w()>S/100||a[j].w()>S/100){
 bool any=false;
 for(int r=0;r<4&&!any;r++)for(int z=0;z<4;z++){
 P p=a[i].pt(r),u=a[j].pt(z)-p;
 if(a[h].hi({-u.y,u.x})>=det(u,p)){any=true;break;}
 }
 if(!any)return true;
 }
 }
 for(int i=0;i<5;i++){
 int j=(i+1)%5,h=(i+3)%5;
 if(forbid(a[i],a[j],a[h]))return true;
 if(thin(a[i],a[j],a[h])&&thin(a[i],a[j],a[(i+2)%5])&&thin(a[i],a[j],a[(i+4)%5]))return true;
 }
 if(small(a)){nearby++;return true;}
 int id=1;
 for(int i=2;i<5;i++)if(a[i].w()>a[id].w())id=i;
 if(a[id].w()<=1)return false;
 auto [p,q]=cut(a[id],a[id].t-a[id].b>a[id].r-a[id].l);
 for(auto v:{p,q}){
 a[id]=v;if(id==2)a[0]={-v.r,-v.l,0,0};
 if(!solve5(a,dep+1))return false;
 }
 return true;
}

ll guards=0,domains=0;
bool excludeSixth(Z a,int dep,bool noextra){
 if(++guards>5000000)return false;
 maxdepth=max(dep,maxdepth);
 if(a[3].b>a[4].t)return true;
 for(int i=0;i<5;i++){
 int j=(i+1)%5,h=(i+2)%5;
 if(maxd(a[i],a[j])<sq(sep)||mind(a[i],a[h])>sq(2*a[2].r))return true;
 }
 for(int i=0;i<5;i++){
 int j=(i+1)%5,h=(i+3)%5;
 if(forbid(a[i],a[j],a[h]))return true;
 if(!noextra&&i==0&&dep%4==0)noextra=!more({-a[2].r,a[2].r,-a[4].t,a[4].t},{a.begin(),a.end()},15);
 if(noextra)return true;
 }
 if(dep>=17)return false;
 int id=1;
 for(int i=2;i<5;i++)if(a[i].w()>a[id].w())id=i;
 if(a[id].w()<=1)return false;
 auto [p,q]=cut(a[id],a[id].t-a[id].b>a[id].r-a[id].l);
 for(auto v:{p,q}){
 a[id]=v;if(id==2)a[0]={-v.r,-v.l,0,0};
 if(!excludeSixth(a,dep+1,noextra))return false;
 }
 return true;
}

ll visits=0;
bool refine(V v,int dep){
 if(++visits>500000||dep>=9)return false;
 V f=A;
 f.insert(f.end(),v.begin(),v.end());
 if(!filter(f))return true;
 erase_if(f,[&](R u){return any_of(A.begin(),A.end(),[&](R t){return maxd(t,u)<sq(sep);});});
 int id=-1;ll best=LLONG_MAX;
 V set;
 for(int i=0;i<2*ndir;i++){
 ll u=-LLONG_MAX;
 for(auto t:f)u=max(u,t.hi(ns[i^1]));
 for(auto t:A)u=max(u,t.hi(ns[i^1]));
 bool has=false;
 for(auto t:A)if(t.hi(ns[i])+u>mw[i])has=true;
 if(has)continue;
 V tmp;for(auto t:f)if(t.hi(ns[i])+u>mw[i])tmp.push_back(t);
 if(tmp.empty())return true;
 if((ll)tmp.size()<best){best=tmp.size();set=move(tmp);id=i;}
 }
 if(id<0)return false;
 for(auto x:set){
 V b;
 for(auto y:f)if(maxd(x,y)>=sq(sep)&&pairOK(x,y))b.push_back(y);
 A.push_back(x);
 bool ok=refine(move(b),dep+1);
 A.pop_back();
 if(!ok)return false;
 }
 return true;
}
int solve(int l,int r,int x,int y,int g,int nit){
 A={{-r,-l,0,0},{l,r,0,0},{x,x+g,y,y+g}};
 D2=sq(2*r);
 if(maxd(A[0],A[2])<sq(sep)||!ok(A,A[2],2))return 1;
 R box{-r,r,-y-g,y+g};
 V v{box},w;
 for(int i=0;i<nit;i++){
 w.clear();
 for(auto f:v){
 auto [a,b]=cut(f,f.t-f.b>f.r-f.l);
 for(auto u:{a,b})if(ok(A,u,A.size())&&all_of(A.begin(),A.end(),[&](R t){return maxd(t,u)>=sq(sep);}))w.push_back(u);
 }
 swap(v,w);
 if(i<6||i%2==0)continue;
 for(auto a:A)v.push_back(a);
 if(!filter(v))return i;
 erase_if(v,[&](R a){return any_of(A.begin(),A.end(),[&](R b){return maxd(a,b)<sq(sep);});});
 if(v.size()>10000)break;
 }
 R B=nil,F=nil;
 for(auto u:v)if(u.b>=S*4/5&&u.l>=S/4)B.add(u);else if(u.b<=-S*618LL/1000&&u.l>=-S/5&&u.r<=S/5)F.add(u);
 if(x>-S/3||B.bad()||F.bad())return refine(v,0);
 V w1=A,w2=A;
 for(auto u:v){
 if(!(u.b>=S*4/5&&u.l>=S/4))w1.push_back(u);
 if(!(u.b<=-S*618LL/1000&&u.l>=-S/5&&u.r<=S/5))w2.push_back(u);
 }
 if(!narrow(w1)||!narrow(w2))return refine(v,0);
return excludeSixth({A[0],F,A[1],B,A[2]},0,false)||refine(v,0);
}
int branch(int l,int x,int y,int g,int nit,int dep){
 ++domains;if(solve(l,l+g,x,y,g,nit))return 1;
 if(!dep)return 0;
 int h=g/2;
 for(int i=0;i<8;i++)if(!branch(l+(i&1)*h,x+((i>>1)&1)*h,y+((i>>2)&1)*h,h,nit+2,dep-1))return 0;
 return 1;
}
int main(){
 init();
 int a=809LL*S/1000,b=131LL*S/100,t=618LL*S/1000;
 bool ok=solve5({R{-b,-a,0,0},R{-b,b,-S,-t},R{a,b,0,0},R{-b,b,0,S},R{-b,b,t,S}},0);
 cout<<"at most five: "<<(ok?"PASS":"FAIL")<<" nodes="<<work<<" local="<<nearby<<" depth="<<maxdepth<<endl;
 if(!ok)return 1;
 int failed=0,roots=0;
 constexpr int g=S/32;
 for(int d=25;d<=41;d++){
   for(int x=-d-1;x<0;x++)for(int y=25;y<32;y++){
      ++roots;
      if(!branch(d*g,x*g,y*g,g,14,3)){
          cout<<"unresolved "<<d<<" "<<x<<" "<<y<<endl;
          ++failed;
      }
   }
   cout<<"d_bin="<<d<<" roots="<<roots<<" boxes="<<domains<<" filters="<<filters<<" guards="<<guards<<" branches="<<visits<<" failed="<<failed<<endl;
 }
 cout<<"six or more: "<<(failed?"FAIL":"PASS")<<endl;
 return failed?1:0;
}
