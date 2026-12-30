# Odd spanning trees under a degree-sum condition

All graphs are finite and simple. An *odd spanning tree* (OST) is a spanning tree all of whose vertices have odd degree. `codeg(u,v)` is the number of common neighbours, `N(v)` the neighbourhood, n the order.

**Exceptional graphs.** A connected graph G of even order is *exceptional* if
(E1) G is bipartite and both parts have even size, or
(E2) G has a bridge whose removal leaves two components of even order.
An exceptional graph has no OST (Zheng–Wu): for a spanning tree T with all degrees odd and S ⊆ V, e_T(S, V∖S) ≡ |S| (mod 2). In (E1) take S a part: e_T = n−1 is odd. In (E2) take S a side: e_T = 1.

**Theorem 1.** For every ε > 0 there is n₀ such that the following holds. Let G be connected, of even order n ≥ n₀, with d(u)+d(v) ≥ (2/3+ε)n for all distinct nonadjacent u, v. Then G has an OST if and only if G is not exceptional.

**Corollary 2.** Problem 6.1 of Chen–Zhang–Li (arXiv 2612.42630), which assumes d(u)+d(v) ≥ n−2, has a positive answer for all sufficiently large n.

**Proposition 3 (2/3 is best possible).** For every even m ≥ 2 there is a connected non-exceptional graph of order n = 3m with minimum degree m = n/3 (so all degree sums are ≥ 2n/3) and no OST. So the ε in Theorem 1 cannot be dropped.

## 1. Proof of Proposition 3

Let G be the union of K_{m+1} and K_{m,m} with exactly one common vertex v. Let A ∋ v and B be the parts of K_{m,m}. The order is (m+1)+2m−1 = 3m, even, and the minimum degree is m. G contains a triangle, so it is not bipartite, and it has no bridge. Let T be an OST. As v is a cut vertex, the restriction of T to K_{m,m} is a spanning tree of K_{m,m}, so T has 2m−1 edges between A and B, an odd number. All edges of G at B go to A, so this number is Σ_{b∈B} d_T(b), a sum of m odd numbers, which is even. Contradiction. ∎

**Remark.** Proposition 3 gives such graphs for n ≡ 0 (mod 6). For the other even orders the same argument works with unequal sizes. Let K_c (c ≥ 3) and K_{a,b} (a, b ≥ 2, a even) share exactly one vertex, which lies in the part A of size a, with n = c+a+b−1. An OST would have a+b−1 ≡ b+1 edges between A and B, but this number is a sum of b odd numbers, so it is ≡ b (mod 2). Taking (c−1,a,b) = (2k,2k,2k), (2k+1,2k,2k+1), (2k+1,2k+2,2k+1) for n = 6k, 6k+2, 6k+4 gives, for every even n ≥ 6, a non-exceptional graph with minimum degree ⌊n/3⌋ and no OST.

## 2. The parity-switching lemma

**Lemma 4.** Let T₀ be a subtree of G, K ⊆ V(T₀), O = V(G)∖V(T₀). Suppose every vertex of V(T₀)∖K has odd degree in T₀. Let f: O → K with f(w) ∈ N(w), let K = K₁ ⊔ … ⊔ K_r, and suppose:
(a) for each i there is a tree S_i on vertex set K_i and distinct witnesses w_e ∈ O for all edges e of S_1, …, S_r, such that for e = uv the vertex w_e is adjacent to u and v and f(w_e) ∈ {u,v};
(b) for each i, Σ_{v∈K_i} (d_{T₀}(v) + |f⁻¹(v)| + 1) is even.
Then G has an OST.

*Proof.* Attach each w ∈ O as a leaf at f(w). This is a spanning tree; the only vertices that can have even degree lie in K. Changing f(w_e) from one end of e to the other changes the parity at exactly the two ends of e. By (b) the number of even vertices in K_i is even. Pair them, and for each pair switch along the path of S_i between them (switching an edge twice = not at all). All parities in K_i become odd. ∎

**Remark (total parity).** If n is even and T₀ is a tree, the sum of the expressions in (b) over all i is even: Σ_{v∈K} d_{T₀}(v) + |O| + |K| ≡ Σ_{v∈V(T₀)} d_{T₀}(v) − |V(T₀)∖K| + |O| + |K| ≡ |V(T₀)|+|O| = n ≡ 0 (mod 2). So for r = 1 condition (b) is automatic, and for r = 2 it is enough to check i = 1.

## 3. Set-up for Theorem 1

We may assume ε ≤ 1/10. Put η = ε/20, θ = η²/40, and let n be large. Let
L = {v : d(v) < (1/3+ε/2)n}, H = V∖L, s = |L|.
Two vertices of L have degree sum < (2/3+ε)n, so L is a clique, and s ≤ (1/3+ε/2)n + 1 if L ≠ ∅.

We assume G is not exceptional and construct an OST. Case I: δ(G) ≥ ηn. Case II: δ(G) < ηn.

## 4. Case I: δ(G) ≥ ηn

Let J be the graph on V with u ~_J v iff codeg(u,v) ≥ θn.

**Claim 5.** Every vertex has at least η²n/4 J-neighbours.
*Proof.* Σ_{u≠v} codeg(u,v) = Σ_{w∈N(v)} (d(w)−1) ≥ ηn(ηn−1) ≥ η²n²/2. The J-non-neighbours contribute at most θn², each J-neighbour at most n. So there are at least (η²/2−θ)n ≥ η²n/4 J-neighbours. ∎

**Claim 6.** For every W₀ ⊆ V with |W₀| ≤ 1, J − W₀ has at most two components.
*Proof.* If u₁,u₂,u₃ are pairwise not J-adjacent then n ≥ |∪N(u_i)| ≥ Σd(u_i) − Σcodeg, so Σd(u_i) ≤ (1+3θ)n. (∗)
Three vertices of H have degree sum ≥ (1+3ε/2)n > (1+3θ)n, so H∖W₀ meets at most two components.
Suppose s ≤ ηn/4. For v ∈ L∖W₀, Σ_{h∈H∖(W₀∪{v})} codeg(v,h) ≥ Σ_{w∈N(v)} (d(w)−s−2) ≥ ηn(3ηn/4−2) ≥ η²n²/2 > θn², so v is J-adjacent to a vertex of H∖W₀. So there are at most two components.
Suppose s > ηn/4. Two vertices of L have at least s−2 ≥ θn common neighbours, so L∖W₀ lies in one component. So there are at most three components. If there are three, then one of them is L∖W₀ itself, and H∖W₀ meets the other two. Let l ∈ L∖W₀. We have |H∖W₀| ≥ n−s−1 ≥ (2/3−ε/2)n−2 > (1/3+ε/2)n > d(l), so some h ∈ H∖W₀ is not adjacent to l. Let h' ∈ H∖W₀ be in the third component. Then l,h,h' are pairwise not J-adjacent and d(l)+d(h)+d(h') ≥ (2/3+ε)n+(1/3+ε/2)n, contradicting (∗). ∎

**Claim 7 (choice of K).** Assume δ(G) ≥ ηn. There is C = C(ε) such that the following holds for all large n. Let W₀ ⊆ V, |W₀| ≤ 1, G−W₀ connected, F ⊆ V∖W₀, |F| ≤ 3. Then there is K with F ⊆ K ⊆ V∖W₀, |K| ≤ C log n, such that every vertex of G has at least two neighbours in K, G[K] is connected, and J[K∩U] is connected and nonempty for each component U of J−W₀. If moreover U₁,…,U_q (q ≤ 2) are pairwise disjoint subsets of V∖W₀ such that each G[U_i] either is connected with minimum degree at least ηn−1, or is obtained from such a graph by adding one vertex with at least one neighbour in it, then we can also have G[K∩U_i] connected for each i.
*Proof.* A random set K₀ of size C₁ log n in V∖W₀ contains, with positive probability, at least two G-neighbours and at least two J-neighbours of every vertex of G, since both neighbourhoods have linear size (Claim 5). Fix such a K₀. Then
(†) every vertex of V∖W₀ has a G-neighbour in K₀, and a J-neighbour in K₀ lying in its own component of J−W₀.
A connected graph on at most n vertices with minimum degree at least cn−2 has diameter D ≤ 4/c for large n: vertices at distances 0, 3, 6, … along a shortest path have disjoint closed neighbourhoods, so (D/3)(cn−1) < n. This applies to G−W₀, to the components of J−W₀, and (up to an additive 2) to G[U_i]. Build K in two steps.
(i) Join every vertex of K₀∪F to one fixed vertex of K₀∪F by a path of bounded length in G−W₀. For each component U of J−W₀, join every vertex of (K₀∪F)∩U to one fixed vertex of this set by a path of bounded length in J[U]. Let K' be the set of all vertices obtained.
(ii) For each i, join every vertex of K'∩U_i to one fixed vertex of K'∩U_i by a path of bounded length in G[U_i]. The new vertices lie in U_i, and the U_i are disjoint, so this does not change K∩U_j for j ≠ i. So G[K∩U_i] is connected for each i.
By (i), K₀∪F lies in one component of G[K], and (K₀∪F)∩U lies in one component of J[K∩U] for each U. By (†), every other vertex of K is G-adjacent to a vertex of K₀, and J-adjacent to a vertex of K₀ in its own component U. So G[K] and J[K∩U] are connected, and K∩U ≠ ∅. Each step multiplies the size by at most a constant. ∎

In all uses below |K| = O(log n), so two J-adjacent vertices have at least θn−|K| > 2|K| common neighbours outside K, and distinct witnesses avoiding any given vertex can be chosen greedily.

**I.1. J connected.** Take K from Claim 7 with W₀ = F = ∅, T₀ a spanning tree of G[K], r = 1, S₁ a spanning tree of J[K]. Choose witnesses, put f(w_e) at an end of e, and choose f elsewhere arbitrarily among neighbours in K. (b) is automatic. Lemma 4 gives an OST.

**I.2. J disconnected.** By Claim 6, J has exactly two components V₁, V₂. Call w ∈ V *mixed* if it has neighbours in both V₁ and V₂.

*I.2a. There is a mixed w such that G−w is connected.* By Claim 5, V_i∖{w} ≠ ∅; it is a union of components of J−w, so by Claim 6 the components of J−w are exactly V₁∖{w} and V₂∖{w}. Let p_i ∈ N(w)∩V_i. Apply Claim 7 with W₀={w}, F={p₁,p₂}. Let K_i = K∩V_i, T₀ a spanning tree of G[K], S_i a spanning tree of J[K_i], with witnesses different from w. Choose f on O∖{w} as before. Finally, w ∈ O because K avoids W₀ = {w}, and we choose f(w) ∈ {p₁,p₂} such that (b) holds for i = 1; by the remark it holds for i = 2. Lemma 4 gives an OST.

*I.2b. There are mixed vertices, and each is a cut vertex of G.* Let w be mixed. Vertices in different components of G−w have codegree at most 1 < θn, so each component of J−w lies in a component of G−w. By Claim 6, G−w has exactly two components A₁, A₂ and these are the components of J−w. As V₁∖{w}, V₂∖{w} are nonempty unions of components of J−w, they are A₁, A₂ in some order. Say w ∈ V₁, V₁ = A₁∪{w}, V₂ = A₂. All edges between V₁ and V₂ contain w. Let r = |N(w)∩V₂| ≥ 1. As w is a cut vertex it also has a neighbour in A₁. Note |V₁| ≡ |V₂| (mod 2).
If |V₁| is even and r = 1, the edge from w to V₂ is a bridge with both sides even: (E2), excluded. Otherwise put e = 1 if |V₁| is odd, e = 2 if |V₁| is even, so r ≥ e; choose distinct p₁,…,p_e ∈ N(w)∩V₂. Apply Claim 7 with W₀=∅, F={w,p₁,…,p_e}, U₁=V₁, U₂=V₂. (G[A_i] is connected with minimum degree ≥ ηn−1.) Let K_i = K∩V_i. Let T₀ consist of a spanning tree of G[K₁], the edges wp₁,…,wp_e, and a spanning forest of G[K₂] with e components, each containing exactly one p_j (delete an edge of the p₁–p₂ path of a spanning tree if e = 2). T₀ is a tree on K. A vertex of A₁ outside K has all its neighbours in V₁, hence has a neighbour in K₁. A vertex of A₂ outside K has at least two neighbours in K, all in A₂∪{w}, hence one in K₂. So we can choose f with f(w') ∈ K_i for w' ∈ V_i∖K. Witnesses: for an edge uv of S₁ ⊆ J[K₁], u≠w say, and all common neighbours are in N(u) ⊆ V₁; for an edge of S₂ all common neighbours are in V₂∪{w} and w ∈ K. So witnesses for S_i lie in V_i, compatible with this f. Now
Σ_{v∈K₁}(d_{T₀}(v)+|f⁻¹(v)|+1) = 2(|K₁|−1)+e+|V₁∖K₁|+|K₁| ≡ e+|V₁| ≡ 0 (mod 2).
Lemma 4 gives an OST.

*I.2c. No mixed vertex.* Every v has N(v) ⊆ V₁ or N(v) ⊆ V₂ (N(v) ≠ ∅); call this index the type of v. J-adjacent vertices have a common neighbour, so have the same type; so the type is constant, t_i, on V_i. If t_i = i for both, G is disconnected, impossible. If t₁ = t₂ = 1, a vertex v ∈ V₂ has a neighbour u ∈ V₁, and u has the neighbour v ∈ V₂, contradicting t₁=1; the case t₁=t₂=2 is symmetric. So t₁=2, t₂=1 and G is bipartite with parts V₁, V₂. As G is not exceptional, |V₁| and |V₂| are odd. Take K from Claim 7 (W₀=F=∅), K_i=K∩V_i, T₀ a spanning tree of G[K]. Then f necessarily maps V₂∖K to K₁ and V₁∖K to K₂; witnesses for S₁ lie in V₂ and conversely. Now
Σ_{v∈K₁}(d_{T₀}(v)+|f⁻¹(v)|+1) = (|K|−1)+(|V₂|−|K₂|)+|K₁| ≡ |V₂|−1 ≡ 0 (mod 2).
Lemma 4 gives an OST. This completes Case I.

## 5. Case II: δ(G) < ηn

Let l₀ have degree < ηn, B = N[l₀], Q = V∖B. Then |B| ≤ ηn+1 and each q ∈ Q satisfies d(q) ≥ (2/3+ε−η)n ≥ (2/3)n. So
(1) q has at least (2/3)n − ηn − 1 neighbours in Q;
(2) q, q' ∈ Q have at least d(q)+d(q')−n ≥ n/3 common neighbours in G, hence at least n/3 − ηn − 1 in Q.
Let B₁ be the set of vertices of B with a neighbour in Q and B₀ = B∖B₁. Then l₀ ∈ B₀, and B₁ ≠ ∅ as G is connected. Let β = |B₀| ≥ 1. All vertices of B∖{l₀} are adjacent to l₀.

*The set K.* In each subcase we use a set K ⊆ Q, containing at most two prescribed vertices, one neighbour of each b ∈ B₁, and a random set of O(log n) vertices so that each vertex of Q has a neighbour in K, plus common neighbours making G[K] connected (possible by (2)); this last step adds at most as many vertices as K already has. So |K| ≤ 2ηn + O(log n) + 6 < n/20, as η ≤ 1/200. By (2) any two vertices of K have at least n/3 − ηn − 1 − |K| > |K| + 1 common neighbours in Q∖K. So condition (a) of Lemma 4 can be satisfied with r = 1 and any tree S₁ on K, for any T₀ with V(T₀)∩Q = K; (b) is automatic. Hence:

(3) *It suffices to find a subtree T₀ with V(T₀)∩Q = K such that all vertices of V(T₀)∩B have odd degree in T₀ and B∖V(T₀) ⊆ B₁.*

**II.a. Some b₁ ∈ B₁ has two neighbours q, q' in Q.** Let K contain q, q'. Let T₀ contain a spanning forest of G[K] with two components, one containing q and the other q', and the edges b₁q, b₁q'.
- β odd: add b₁l₀ and l₀b for b ∈ B₀∖{l₀}. Degrees: b₁: 3; l₀: 1+(β−1) = β, odd; the others 1. 
- β even, |B₁| ≥ 2: pick b₂ ∈ B₁∖{b₁} and do the same, adding also l₀b₂. l₀ has degree β+1, odd; b₂ has degree 1.
- β even, B₁ = {b₁}, b₁ adjacent to some b ∈ B₀∖{l₀}: use instead a spanning tree of G[K], the edges b₁q, b₁l₀, b₁b and l₀b' for b' ∈ B₀∖{l₀,b}. Degrees: b₁: 3; l₀: 1+(β−2), odd; the others 1.
- β even, B₁ = {b₁}, N(b₁)∩B₀ = {l₀}: then b₁l₀ is a bridge, one side is B₀, of even order β; the other side is then also even: (E2), excluded.

In the first three cases B∖V(T₀) ⊆ B₁ and (3) applies.

**II.b. Every vertex of B₁ has exactly one neighbour in Q.** Then all vertices of B have degree at most |B| ≤ ηn+1, so any two have degree sum < (2/3)n, and B is a clique. Let b₁ ∈ B₁, with neighbour q ∈ Q; let q ∈ K. Let T₀ contain a spanning tree of G[K] and b₁q.
- |B| odd: add b₁b for all b ∈ B∖{b₁}. b₁ has degree |B|, odd.
- |B| even, |B₁| ≥ 2: pick b₂ ∈ B₁∖{b₁} and add b₁b for b ∈ B∖{b₁,b₂}. b₁ has degree |B|−1, odd.
- |B| even, B₁={b₁}: b₁q is a bridge with a side B of even order: (E2), excluded.

In the first two cases (3) applies. This completes the proof of Theorem 1. ∎

*Proof of Corollary 2.* Apply Theorem 1 with ε = 1/6: n−2 ≥ (5/6)n for n ≥ 12. ∎

## 6. Small orders

For n = 10, `search.cpp` with `nauty-geng` checks all connected graphs with d(u)+d(v) ≥ 7 = n−3 for nonadjacent pairs, a weaker condition than the one in Problem 6.1 (n−2 = 8): exactly 21 have no OST and all 21 are exceptional. So the answer to Problem 6.1 is also positive for n = 10. A separate program confirmed these numbers. For n = 12 and n = 14 a targeted, non-exhaustive search under d(u)+d(v) ≥ n−2 found no counterexample; this proves nothing for these orders. The separate program and the programs for n = 12, 14 are not included in this repository. No explicit n₀ is computed here. The orders 12 ≤ n < n₀ of Problem 6.1 are covered by a different argument in [FULL.md](FULL.md).
