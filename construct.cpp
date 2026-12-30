// Runs the construction of FULL.md on graphs with minimum degree k <= n/2-2 and Ore sum >= n-2.
// usage: nauty-geng -cq 10 | ./construct        (all graphs given in graph6)
//        ./construct random N TRIALS SEED       (random edge-deleted graphs of even order N)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; int n; u g[64]; map<string,long> cnt; u par[64];
#define P __builtin_popcountll
#define C __builtin_ctzll
[[noreturn]] void bad(string s){printf("FAIL %s n=%d\n",s.c_str(),n);for(int i=0;i<n;i++)printf("%llx ",g[i]);puts("");exit(1);}
struct Tree{u t[64];u V;void init(){memset(t,0,sizeof t);V=0;}
 void add(int a,int b){if(!(g[a]>>b&1))bad("not an edge");if(t[a]>>b&1)bad("double");t[a]|=1ull<<b;t[b]|=1ull<<a;V|=1ull<<a|1ull<<b;}
 bool odd(){int e=0;for(u x=V;x;x&=x-1){int v=C(x);if(!(P(t[v])&1))return 0;e+=P(t[v]);}if(e!=2*(P(V)-1))return 0;
  u R=V&-V,O=0;while(O!=R){O=R;for(u x=O;x;x&=x-1)R|=t[C(x)];}return R==V;}};
bool ore(){for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(g[i]>>j&1)&&P(g[i])+P(g[j])<n-2)return 0;return 1;}
bool conn(){u R=1,O=0;while(O!=R){O=R;for(u x=O;x;x&=x-1)R|=g[C(x)];}return P(R)==n;}
bool bridgeEven(int a,int b,int side){g[a]^=1ull<<b;g[b]^=1ull<<a;u R=1ull<<a,O=0;while(O!=R){O=R;for(u x=O;x;x&=x-1)R|=g[C(x)];}g[a]^=1ull<<b;g[b]^=1ull<<a;return !(R>>b&1)&&P(R)==side&&side%2==0;}
int first(u x){if(!x)bad("empty choice");return C(x);}
void run(){ // assumes connected, ore
 int l=0;for(int i=0;i<n;i++)if(P(g[i])<P(g[l]))l=i;int k=P(g[l]);if(k>n/2-2){cnt["delta>=n/2-1 (Theorem 2.2)"]++;return;}
 u X=g[l],all=(n==64?~0ull:(1ull<<n)-1),Q=all&~X&~(1ull<<l),X1=0;for(u x=X;x;x&=x-1)if(g[C(x)]&Q)X1|=x&-x;
 Tree T;T.init();string c;auto star=[&](u L){for(u x=L;x;x&=x-1)T.add(l,C(x));};
 if(k%2){int a=-1;for(u x=X;x;x&=x-1)if(P(g[C(x)]&Q)>=2)a=C(x);
  if(a>=0){c="A1";star(X);u y=g[a]&Q;T.add(a,C(y));y&=y-1;T.add(a,C(y));}
  else{ for(u x=X|1ull<<l;x;x&=x-1)if((g[C(x)]|1ull<<C(x))&(X|1ull<<l)^(X|1ull<<l))bad("not clique");
   if(P(X1)==1){int b=C(X1);if(!bridgeEven(b,C(g[b]&Q),k+1))bad("bridge");cnt["A2 exceptional"]++;return;}
   u NQ=0;for(u x=X1;x;x&=x-1)NQ|=g[C(x)]&Q;int a1=C(X1),q1=C(g[a1]&Q),a2=-1;u rest;
   if(P(NQ)>=2){c="A3";for(u x=X1;x;x&=x-1)if(!(g[C(x)]>>q1&1))a2=C(x);int q2=C(g[a2]&Q);rest=(X|1ull<<l)&~(1ull<<a1)&~(1ull<<a2);
     T.add(a1,q1);T.add(a2,q2);T.add(a1,a2);int b=C(rest);T.add(a1,b);for(u x=rest&(rest-1);x;x&=x-1)T.add(a2,C(x));}
   else{c="A4";a2=C(X1&(X1-1));rest=(X|1ull<<l)&~(1ull<<a1)&~(1ull<<a2);T.add(q1,a1);T.add(q1,a2);T.add(q1,first(g[q1]&Q));for(u x=rest;x;x&=x-1)T.add(a1,C(x));}
  }}
 else{int a=-1;for(u x=X1;x;x&=x-1)if(g[C(x)]&X)a=C(x);
  if(a>=0){c="B1";int b=C(g[a]&X);star(X&~(1ull<<b));T.add(a,b);int q=C(g[a]&Q);T.add(a,q);u y=g[q]&Q;T.add(q,first(y));y&=y-1;T.add(q,first(y));}
  else if(P(X1)==1){int b=C(X1);if(!bridgeEven(l,b,k))bad("bridge2");cnt["B2 exceptional"]++;return;} // cannot happen: see Case B2 of FULL.md
  else{int a1=-1,b1=-1;for(u x=X1;x;x&=x-1)for(u y=X1;y;y&=y-1){int p=C(x),r=C(y);if(p!=r&&(g[p]&g[r]&Q)&&P(g[p]&Q)>=2){a1=p;b1=r;}}
   if(a1>=0){c="B3";int q=C(g[a1]&g[b1]&Q),q2=C(g[a1]&Q&~(1ull<<q));star(X&~(1ull<<b1));T.add(a1,q);T.add(a1,q2);T.add(q,b1);T.add(q,first(g[q]&Q&~(1ull<<q2)));}
   else{if(k!=2)bad("k>=4 no common");c="B4";a1=C(X);b1=C(X&(X-1));if(P(g[a1]&Q)<P(g[b1]&Q))swap(a1,b1);int s=C(g[b1]&Q);int q=first(g[a1]&Q&g[s]);int q2=first(g[a1]&Q&~(1ull<<q));
    T.add(l,a1);T.add(a1,q);T.add(a1,q2);T.add(q,s);T.add(s,b1);u F=Q&~(1ull<<q)&~(1ull<<q2)&~(1ull<<s);int p=first(g[q]&F);T.add(q,p);T.add(s,first(g[s]&F&~(1ull<<p)));}
  }}
 if(!T.odd())bad("seed not odd "+c);if((T.V&(X|1ull<<l))!=(X|1ull<<l)||P(T.V)<k+3)bad("seed "+c);
 while(T.V!=all){int s=-1;u R=all&~T.V;for(u x=T.V;x;x&=x-1)if(P(g[C(x)]&R)>=2){s=C(x);break;}if(s<0)bad("lemma "+c);u y=g[s]&R;T.add(s,C(y));y&=y-1;T.add(s,C(y));}
 if(!T.odd())bad("final");cnt[c]++;}
int main(int ac,char**av){if(ac>1){n=atoi(av[2]);long N=atol(av[3]);mt19937 r(atoi(av[4]));
  for(long z=0;z<N;z++){ // vertex 0 gets a prescribed low degree, then random deletions keeping the hypothesis
   for(int i=0;i<n;i++)g[i]=((n==64?~0ull:(1ull<<n)-1))&~(1ull<<i);int k=1+r()%(n/2-2),s=r()%(k+1);
   auto del=[&](int i,int j){g[i]&=~(1ull<<j);g[j]&=~(1ull<<i);};
   for(int j=k+1;j<n;j++){del(0,j);} int mode=r()%4; if(mode)for(int i=1;i<=k;i++)for(int j=k+1;j<n;j++)if(mode==1||(int)(r()%(k+1))>s||(mode==3&&i>2))del(i,j);
   for(int i=1;i<=k&&mode>=1;i++)if(!(g[i]>>(k+1)))if(r()%3==0){int j=mode==2?k+1:k+1+r()%(n-k-1);g[i]|=1ull<<j;g[j]|=1ull<<i;}
   if(!conn()||!ore()){cnt["(rejected)"]++;continue;}
   int D=r()%2?4*n*n:r()%(n*n);for(int t=0;t<D;t++){int i=r()%n,j=r()%n;if(i==j||!(g[i]>>j&1))continue;if(P(g[0])<=k&&(i==0||j==0)&&r()%8)continue;del(i,j);bool ok=1;for(int x:{i,j})for(int y=0;y<n;y++)if(y!=x&&!(g[x]>>y&1)&&P(g[x])+P(g[y])<n-2)ok=0;if(!ok||!conn()){g[i]|=1ull<<j;g[j]|=1ull<<i;}}
   run();}}
 else{string s;while(cin>>s){n=s[0]-63;int k=0;memset(g,0,sizeof g);for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){g[i]|=1ull<<j;g[j]|=1ull<<i;}
  if(!ore()){cnt["(rejected)"]++;continue;}run();}}
 for(auto&p:cnt)printf("%-32s %ld\n",p.first.c_str(),p.second);}
