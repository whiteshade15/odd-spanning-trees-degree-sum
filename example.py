"""Proposition 3 for m=2, 4 and controls, by brute force DP. Usage: python3 example.py"""
def has_ost(n, adj):
    F=(1<<n)-1; E=[0]*(1<<n); O=[0]*(1<<n)   # E[S]: roots v having an even number of children in S
    for S in range(1,F+1):
        if S&(S-1)==0: E[S]=S; continue
        for v in range(n):
            if not S>>v&1: continue
            R=S^(1<<v); low=R&-R; R2=R^low; A=R2; e=o=False
            while True:
                C=A|low; rest=S^C
                if E[C]&adj[v]:
                    o|=bool(E[rest]>>v&1); e|=bool(O[rest]>>v&1)
                if A==0 or (e and o): break
                A=(A-1)&R2
            if e: E[S]|=1<<v
            if o: O[S]|=1<<v
    return O[F]!=0
def graph(n,edges):
    a=[0]*n
    for u,v in edges: a[u]|=1<<v; a[v]|=1<<u
    return a
for m in (2,4):
    # A = 0..m-1 (0 is the shared vertex), B = m..2m-1, rest of the clique = 2m..3m-1
    A=range(m); B=range(m,2*m); C=[0]+list(range(2*m,3*m))
    n=3*m; adj=graph(n,[(a,b) for a in A for b in B]+[(x,y) for x in C for y in C if x<y])
    print("m =",m,"n =",n,"min degree =",min(bin(x).count('1') for x in adj),"OST:",has_ost(n,adj))
print("control K_{3,3} OST:",has_ost(6,graph(6,[(i,j) for i in range(3) for j in range(3,6)])),
      " K_{4,4} OST:",has_ost(8,graph(8,[(i,j) for i in range(4) for j in range(4,8)])))
