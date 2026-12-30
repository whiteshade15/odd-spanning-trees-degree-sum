#include <bits/stdc++.h>
using namespace std; int n; unsigned adj[16]; unsigned E[1<<14],O[1<<14];
bool exact(){int F=(1<<n)-1;for(int S=1;S<=F;S++){E[S]=O[S]=0;if(!(S&(S-1))){E[S]=S;continue;}
 for(int s=S;s;s&=s-1){int v=__builtin_ctz(s);int R=S^(1<<v),low=R&-R,R2=R^low;bool e=0,o=0;
 for(int A=R2;;A=(A-1)&R2){int C=A|low,rest=S^C;if(E[C]&adj[v]){if(E[rest]>>v&1)o=1;if(O[rest]>>v&1)e=1;if(e&&o)break;}if(!A)break;}
 if(e)E[S]|=1u<<v;if(o)O[S]|=1u<<v;}}return O[F]!=0;}
mt19937 rg(1);
bool heur(){ for(int t=0;t<40;t++){int in=1<<(rg()%n);int par[16];int deg[16]={0};unsigned T[16]={0};int F=(1<<n)-1;
  while(in!=F){int v;do v=rg()%n;while(in>>v&1);unsigned w=adj[v]&in;if(!w)continue;int k=rg()%__builtin_popcount(w);while(k--)w&=w-1;int u=__builtin_ctz(w);T[u]|=1<<v;T[v]|=1<<u;in|=1<<v;}
  for(int it=0;it<60;it++){int bad=0;for(int i=0;i<n;i++)bad+=!(__builtin_popcount(T[i])&1);if(!bad)return true;
   int a=rg()%n;unsigned w=adj[a]&~T[a];if(!w)continue;int k=rg()%__builtin_popcount(w);while(k--)w&=w-1;int b=__builtin_ctz(w);
   // chemin a-b
   int p[16];memset(p,-1,sizeof p);p[a]=a;int st[16],sp=0;st[sp++]=a;while(sp){int x=st[--sp];for(unsigned y=T[x];y;y&=y-1){int z=__builtin_ctz(y);if(p[z]<0){p[z]=x;st[sp++]=z;}}}
   int best=99,bx=-1;auto ev=[&](int i){return !(__builtin_popcount(T[i])&1);};
   for(int x=b;x!=a;x=p[x]){int y=p[x];int f=0;f^=1<<a;f^=1<<b;f^=1<<x;f^=1<<y;int d=0;for(int i=0;i<n;i++)if(f>>i&1)d+=ev(i)?-1:1;if(d<best||(d==best&&rg()%2)){best=d;bx=x;}}
   if(best<=0||rg()%8==0){int y=p[bx];T[bx]^=1<<y;T[y]^=1<<bx;T[a]|=1<<b;T[b]|=1<<a;}}
 }return false;}
int main(int c,char**a){int slack=atoi(a[1]);string s;long g=0,no=0,ex=0;while(cin>>s){n=s[0]-63;int k=0;memset(adj,0,sizeof adj);for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){adj[i]|=1<<j;adj[j]|=1<<i;}
 bool ok=1;for(int i=0;i<n&&ok;i++)for(int j=0;j<i;j++)if(!(adj[i]>>j&1)&&__builtin_popcount(adj[i])+__builtin_popcount(adj[j])<n-slack){ok=0;break;}
 if(!ok)continue;g++;if(heur())continue;if(exact())continue;no++;
 // exceptions
 int col[16];memset(col,-1,sizeof col);bool bip=1;col[0]=0;vector<int>q{0};for(size_t h=0;h<q.size();h++)for(int j=0;j<n;j++)if(adj[q[h]]>>j&1){if(col[j]<0){col[j]=!col[q[h]];q.push_back(j);}else if(col[j]==col[q[h]])bip=0;}
 bool br=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[i]>>j&1){unsigned R=1<<i,O_=0;adj[i]^=1<<j;adj[j]^=1<<i;while(O_!=R){O_=R;for(int x=0;x<n;x++)if(R>>x&1)R|=adj[x];}adj[i]^=1<<j;adj[j]^=1<<i;if(!(R>>j&1)&&__builtin_popcount(R)%2==0)br=1;}
 int c0=0;for(int i=0;i<n;i++)c0+=(col[i]==0);
 if((bip&&c0%2==0)||br)ex++;else cout<<"CONTRE "<<s<<endl;}
 printf("graphes %ld sans OST %ld dont exceptions prevues %ld\n",g,no,ex);}
