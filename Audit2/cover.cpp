#include <cassert>
#include <bits/stdc++.h>
using namespace std;
using L=long long;
using I=__int128_t;
constexpr int S=1<<20;
struct P{int x,y;};
P operator-(P a,P b){return {a.x-b.x,a.y-b.y};}
L sq(L a){return a*a;}
L len(P a){return sq(a.x)+sq(a.y);}
L cross(P a,P b){return L(a.x)*b.y-L(a.y)*b.x;}
L dot(P a,P b){return L(a.x)*b.x+L(a.y)*b.y;}
struct Box{
 P a,b;
 int w()const{return max(b.x-a.x,b.y-a.y);}
 P corner(int i)const{return {i&2?b.x:a.x,i&1?b.y:a.y};}
 L top(P n)const{return dot(n,corner((n.x>0?2:0)+(n.y>0)));}
 array<Box,2> halves()const{
   Box u=*this,v=*this;
   if(b.x-a.x>=b.y-a.y)u.b.x=v.a.x=a.x+(b.x-a.x)/2;
   else u.b.y=v.a.y=a.y+(b.y-a.y)/2;
   return {u,v};
 }
};
using List=vector<Box>;
L near2(Box u,Box v){
 P a=u.a-v.b,b=v.a-u.b;
 return sq(max(0,max(a.x,b.x)))+sq(max(0,max(a.y,b.y)));
}
L far2(Box u,Box v){
 P a=u.a-v.b,b=v.a-u.b;
 return max(sq(a.x),sq(b.x))+max(sq(a.y),sq(b.y));
}
// Test oriented triangles against all three squared edge lengths.
bool impossible(Box a,Box b,Box c){
 if(min({far2(a,b),far2(b,c),far2(c,a)})<=sq(S))return false;
 if(cross(b.a-a.a,c.a-a.a)<0)swap(b,c);
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   P x=a.corner(i),y=b.corner(j),d=y-x;
   L base=len(d);
   for(int k=0;k<4;k++){
     P z=c.corner(k);
     L det=cross(d,z-x);
     if(det<=0 || I(det)*det<=I(sq(S))*max(base,max(len(z-x),len(z-y))))return false;
   }
 }
 return true;
}
bool left(Box a,Box b,Box c){
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   P x=a.corner(i),d=b.corner(j)-x;
   if(c.top({d.y,-d.x})+cross(d,x)>0)return false;
 }
 return true;
}
struct Axis {P n; L cutoff;};
vector<Axis> axes;
void add(P n){
 // 1.61803 strictly below phi
 L l=0,r=2000LL*S;
 while(l+1<r){
   L m=(l+r)/2;
   if(I(m)*m*sq(100000)<=I(len(n))*sq(161803)*sq(S))l=m;else r=m;
 }
 axes.push_back({n,l});
}
void setup(){
 for(int i=-12;i<12;i++){
   for(P n:{P{12,i},P{-i,12}}){add(n);add({-n.x,-n.y});}
 }
}
bool allowed(const List& A,Box z){
 for(size_t i=0;i<A.size();i++){
   if(far2(z,A[i])*25<9*sq(S)||near2(z,A[i])>sq(2*A[1].b.x))return false;
   for(size_t j=0;j<i;j++)if(impossible(A[i],A[j],z))return false;
 }
 return true;
}
// Directional compulsory witnesses, no pair-deletion algorithm.
L calls=0,six=0,extra=0,forced=0;
bool requireSix=true;
bool sixth(const List& A,Box z,int dep){
 ++extra;
 if(!allowed(A,z))return true;
 // angular sort is unnecessary: try two possible cyclic orders
 for(auto order:{array<int,6>{0,3,1,4,2,0},array<int,6>{0,4,1,3,2,0}}){
   bool in=true;
   for(int j=0;j<5&&in;j++)in=left(A[order[j]],A[order[j+1]],z);
   if(in)return true;
 }
 if(!dep)return false;
 for(Box v:z.halves())if(!sixth(A,v,dep-1))return false;
 return true;
}
bool search(List A,List cells,int depth,L limit){
 if(++calls>limit||depth>32)return false;
 if(A.size()==5 && requireSix){
   ++six;
   int x=A[1].b.x,y=A[2].b.y;
   if(sixth(A,{{-x,-y},{x,y}},14))return true;
 }
 for(size_t k=2;k<A.size();k++){
   List prev(A.begin(),A.begin()+k);
   if(!allowed(prev,A[k]))return true;
 }
 erase_if(cells,[&](Box z){return !allowed(A,z);});
 int dir=-1;
 L thresh=0;int best=INT_MAX;
 for(int i=0;i<(int)axes.size();i++){
   auto [n,t]=axes[i];P m={-n.x,-n.y};
   L plus=0,minus=0; // O,E have opposite projections
   for(auto a:A){plus=max(plus,a.top(n));minus=max(minus,a.top(m));}
   if(plus+minus>t)continue;
   for(auto a:cells)minus=max(minus,a.top(m));
   if(plus+minus>t)continue;
   int count=0;
   for(auto z:cells)if(z.top(n)>t-minus)count++;
   if(!count)return true;
   if(count<best){best=count;dir=i;thresh=t-minus;}
 }
 if(dir>=0 && A.size()<9){
   ++forced;
   List chosen;
   for(auto z:cells)if(z.top(axes[dir].n)>thresh)chosen.push_back(z);
   // bundle candidates into a single new anchor, or bisect by location
   while(!chosen.empty()){
     Box h=chosen.back();chosen.pop_back();
     erase_if(chosen,[&](Box z){
       Box u={{min(h.a.x,z.a.x),min(h.a.y,z.a.y)},{max(h.b.x,z.b.x),max(h.b.y,z.b.y)}};
       if(u.w()>S/8)return false;
       h=u;return true;
     });
     A.push_back(h);
     if(!search(A,cells,depth+1,limit))return false;
     A.pop_back();
   }
   return true;
 }
 int k=1;
 for(int j=2;j<(int)A.size();j++)if(A[j].w()>A[k].w())k=j;
 if(A[k].w()<=S/128)return false;
 if(!cells.empty() && A[k].w()<=cells.front().w()/2){
   List v;
   for(Box z:cells)for(auto a:z.halves())for(auto b:a.halves())v.push_back(b);
   return search(A,move(v),depth+1,limit);
 }
 for(Box u:A[k].halves()){
   A[k]=u;
   if(k==1)A[0]={{-u.b.x,0},{-u.a.x,0}};
   if(!search(A,cells,depth+1,limit))return false;
 }
 return true;
}
bool run(int d,int x,int y,int g){
 List a={{{-d-g,0},{-d,0}},{{d,0},{d+g,0}},{{x,y},{x+g,y+g}}};
 if(!allowed({a[0],a[1]},a[2]))return true;
 List v={{{-d-g,-y-g},{d+g,y+g}}};
 for(int i=0;i<10;i++){
   List w;
   for(auto z:v)for(auto u:z.halves())if(allowed(a,u))w.push_back(u);
   v.swap(w);
 }
 return search(a,v,0,calls+50000);
}
// Direct support along the five sides, using integer ceiling for the norm.
bool shortWidth(Box a,Box b,const List& poly){
 if(!near2(a,b))return false;
 P x=b.a-a.a,y=b.b-a.b,n={x.x+y.x,x.y+y.y};
 if(!len(n))return false;
 L l=0,r=8*S;
 while(r-l>1){
   L m=(l+r)/2;
   if(m*m>=len(n))r=m;else l=m;
 }
 assert(r*r>=len(n));
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   P p=a.corner(i),d=b.corner(j)-p;
   if(dot(n,d)<=0)return false;
   for(auto c:poly)for(int t=0;t<4;t++)
     if(I(cross(d,c.corner(t)-p))*r*100000>I(dot(n,d))*161803*S)return false;
 }
 return true;
}
L nodes=0,local=0;
bool five(List p){
 ++nodes;
 if(p[4].b.y<p[3].a.y||p[3].b.x<p[4].a.x||L(p[4].b.y-p[1].a.y)*100000<=161803LL*S)return true;
 for(int i=0;i<5;i++)for(int j=0;j<i;j++){
   if(near2(p[i],p[j])>sq(2*p[2].b.x))return true;
   for(int h=0;h<j;h++)if(impossible(p[h],p[j],p[i]))return true;
 }
 for(int i=0;i<5;i++)if(shortWidth(p[i],p[(i+1)%5],p))return true;
 // centres rounded from 2^24 grid, enclosure checked by audit.py
 P centre[]={{-891972,0},{0,-648056},{891972,0},{551269,S},{-551269,S}};
 bool small=true;
 for(int i=0;i<5;i++)for(int j=0;j<4;j++){
   auto d=p[i].corner(j)-centre[i];
   if(max(abs(d.x),abs(d.y))>500)small=false;
 }
 if(small){++local;return true;}
 int i=4;
 for(int j=3;j>0;j--)if(p[j].w()>p[i].w())i=j;
 if(p[i].w()<=1||nodes>3000000)return false;
 for(auto u:p[i].halves()){
   p[i]=u;
   if(i==2)p[0]={{-u.b.x,0},{-u.a.x,0}};
   if(!five(p))return false;
 }
 return true;
}
int main(){
 setup();
 int a=S*809/1000,b=S*131/100+1,c=S*618/1000;
 bool fin=five({{{-b,0},{-a,0}},{{-b,-S},{b,-c}},{{a,0},{b,0}},{{-b,0},{b,S}},{{-b,c},{b,S}}});
 cout<<"five: "<<fin<<" nodes="<<nodes<<" local="<<local<<endl;
 if(!fin||!local)return 1;
 requireSix=false;
 bool rejected=run(27*S/32,-17*S/32,31*S/32,S/32);
 cout<<"control (sixth not required) excluded="<<rejected<<endl;
 if(rejected)return 1;
 requireSix=true;
 calls=six=extra=forced=0;
 int fails=0,count=0;
 for(int d=25;d<=41;d++){
   for(int x=-d-1;x<0;x++)for(int y=25;y<32;y++){
     ++count;
     if(!run(d*S/32,x*S/32,y*S/32,S/32)){
       if(++fails<25)cout<<"open "<<d<<" "<<x<<" "<<y<<endl;
     }
   }
   cout<<"d="<<d<<" roots="<<count<<" calls="<<calls<<" forced="<<forced<<" five="<<six<<" extra="<<extra<<" open="<<fails<<endl;
 }
 return fails!=0;
}



