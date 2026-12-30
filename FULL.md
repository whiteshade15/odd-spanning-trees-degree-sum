# Odd spanning trees when d(u)+d(v) ≥ n−2: all orders n ≥ 10

All graphs are finite and simple. An *odd tree* is a tree all of whose vertices have odd degree; it has even order. An *odd spanning tree* (OST) of G is a spanning odd tree. As in [PROOF.md](PROOF.md), a connected graph G of even order is *exceptional* if

(E1) G is bipartite and both parts have even size, or
(E2) G has a bridge whose removal leaves two components of even order.

Exceptional graphs have no OST (Zheng–Wu; proof in PROOF.md).

**Theorem A.** Let G be a connected graph of even order n ≥ 10 such that d(u)+d(v) ≥ n−2 for all distinct nonadjacent u, v. Then G has an OST if and only if G is not exceptional.

This is a positive answer to Problem 6.1 of Chen, Zhang and Li, *Extremal and structural results on odd spanning trees*, arXiv 2612.42630v1. The case δ(G) ≥ n/2−1 is their Theorem 2.2. Liu and Wu, as reported by Zheng and Wu, had shown that d(u)+d(v) ≥ n+1 for all nonadjacent u, v guarantees an OST. The new part is Theorem B. It is proved here from first principles, and its proof is formalised in Lean 4 (`lean/OddTrees.lean`). Theorem A also relies on Theorem 2.2 of the preprint, which we use as stated.

**Theorem B.** Let G be a connected graph of even order n ≥ 10 such that d(u)+d(v) ≥ n−2 for all distinct nonadjacent u, v, and suppose δ(G) ≤ n/2−2. Then either G has an OST, or G satisfies (E2).

*Theorem A from Theorem B.* If δ(G) ≤ n/2−2, use Theorem B. If δ(G) ≥ n/2−1, then by Theorem 2.2 of the paper a connected G has an OST unless n ≡ 0 (mod 4) and G is K_{n/2,n/2} minus a matching, which is (E1), or two copies of K_{n/2} joined by one edge, which is (E2), or n ≡ 2 (mod 4) and G = K_{n/2−1,n/2+1}, which is (E1). ∎

## Set-up for Theorem B

Let l be a vertex of minimum degree k = δ(G) ≥ 1, X = N(l), N[l] = X∪{l}, Q = V∖N[l] and m = |Q| = n−1−k. As k ≤ n/2−2,

(1) m ≥ n/2+1 ≥ k+3.

Every q ∈ Q is nonadjacent to l, so d(q) ≥ n−2−k = m−1. For A ⊆ V write d_A(v) = |N(v)∩A|. As d_X(q) ≤ k ≤ m−3,

(2) d(q) ≥ m−1 and d_Q(q) ≥ 2 for all q ∈ Q.

The following lemma uses the method of Lemma 3.1 of Chen, Zhang and Li: take an odd subtree of maximum order among those covering a closed neighbourhood, and count the edges leaving it. The observation that attaching two leaves at a vertex keeps a tree odd is due to Zheng and Wu. The tree in Case B1 extends the one in Claim 1 of that lemma.

**Lemma 1 (extension).** If G has an odd subtree S with N[l] ⊆ V(S) and |V(S)| ≥ k+3, then G has an OST.

*Proof.* Take such an S of maximum order, and let R = V∖V(S), r = |R|. Then R ⊆ Q, r is even and r ≤ n−k−3 = m−2. Suppose r > 0, so r ≥ 2. If a vertex of S had two neighbours in R, attaching both to it as leaves would give a larger odd tree. So every vertex of S has at most one neighbour in R, and l has none; hence e(S,R) ≤ n−r−1. By (2), every u ∈ R has at least m−1−(r−1) = m−r neighbours in S. So r(m−r) ≤ n−r−1 ≤ n−3. Since r ↦ r(m−r) is concave, its minimum on 2 ≤ r ≤ m−2 is attained at the ends, so r(m−r) ≥ 2(m−2) ≥ n−2 by (1), a contradiction. So S is spanning. ∎

By Lemma 1 it is enough to find an odd subtree containing N[l] and at least two further vertices, or to show (E2). Call such a subtree a *seed*. Let X₁ = {a ∈ X : d_Q(a) ≥ 1}. As G is connected and Q ≠ ∅, X₁ ≠ ∅.

## Case A: k odd

The star with centre l and leaf set X is an odd tree.

**A1. Some a ∈ X has two neighbours q, q' ∈ Q.** Add the edges aq, aq' to the star. This is a seed.

From now on d_Q(a) ≤ 1 for all a ∈ X. If a, a' ∈ X were distinct and nonadjacent, each would have degree at most 1+(k−2)+1 = k, so d(a)+d(a') ≤ 2k ≤ n−4, a contradiction. So N[l] is a clique, of even order k+1.

**A2. X₁ = {a}.** The only edge between N[l] and Q is aq, where {q} = N_Q(a). It is a bridge. As G is connected, its removal leaves exactly two components, N[l] and Q, of orders k+1 and n−k−1. Both are even: (E2).

Now |X₁| ≥ 2, so k ≥ 3.

**A3. Two vertices a₁, a₂ ∈ X₁ have different neighbours q₁ ≠ q₂ in Q.** The set N[l]∖{a₁,a₂} has k−1 vertices, an even number ≥ 2. Take the edge a₁a₂, join one vertex of this set to a₁ and all the others (an odd number) to a₂, and add a₁q₁, a₂q₂. Then a₁ has degree 3, a₂ has degree 1+(k−2)+1 = k, and all other vertices are leaves. This is a seed.

**A4. All vertices of X₁ have the same neighbour q in Q.** Choose distinct a₁, a₂ ∈ X₁ and, by (2), p ∈ N_Q(q). Take the edges qa₁, qa₂, qp and join all k−1 vertices of N[l]∖{a₁,a₂} to a₁. Then q has degree 3, a₁ has degree k and all other vertices are leaves. This is a seed.

## Case B: k even

So k ≥ 2.

**B1. Some a ∈ X₁ has a neighbour b ∈ X.** Let q ∈ N_Q(a) and, by (2), let p, p' ∈ N_Q(q) be distinct. Take the edges lx for x ∈ X∖{b}, and ab, aq, qp, qp'. Then l has degree k−1, a has degree 3 (neighbours l, b, q), q has degree 3 and all other vertices are leaves. This is a seed.

From now on no vertex of X₁ has a neighbour in X; in particular X₁ is independent and d(a) = 1+d_Q(a) for a ∈ X₁.

**B2. X₁ = X.** A vertex x ∈ X∖X₁ would have no neighbour in Q∪X₁, so d(x) ≤ k−|X₁| < k = δ(G), which is impossible. So X₁ = X and |X₁| = k ≥ 2. Let a, b ∈ X₁ be distinct. They are nonadjacent, so

(3) d_Q(a)+d_Q(b) ≥ n−4 = m+k−3.

**B3. There are distinct a, b ∈ X₁ with a common neighbour q ∈ Q.** By (3), d_Q(a)+d_Q(b) ≥ 6, so we may assume d_Q(a) ≥ 3. Choose q' ∈ N_Q(a)∖{q} and, by (2), p ∈ N_Q(q)∖{q'}. Take the edges lx for x ∈ X∖{b}, and aq, aq', qb, qp. Then l has degree k−1, a has degree 3 (l, q, q'), q has degree 3 (a, b, p) and all other vertices are leaves. This is a seed.

**B4. No two vertices of X₁ have a common neighbour in Q.** Then d_Q(a)+d_Q(b) ≤ m, so k ≤ 3 by (3), that is k = 2, X = X₁ = {a,b} and m = n−3 ≥ 7. Every q ∈ Q has d_X(q) ≤ 1, so d_Q(q) ≥ m−2 by (2): q is nonadjacent to at most one other vertex of Q. By (3), d_Q(a)+d_Q(b) ≥ m−1 ≥ 6, so we may assume d_Q(a) ≥ 3. Choose s ∈ N_Q(b), then q ∈ N_Q(a) adjacent to s (s ∉ N(a), and s has at most one non-neighbour in Q∖{s}), then q' ∈ N_Q(a)∖{q}. Here q' ≠ s. As q and s each have at least m−2 ≥ 5 neighbours in Q, we can choose p ∈ N_Q(q)∖{s,q'} and then p' ∈ N_Q(s)∖{q,q',p}. Take the edges la, aq, aq', qs, qp, sb, sp'. Then a, q, s have degree 3 and l, q', p, b, p' are leaves. This is an odd tree on 8 vertices containing N[l], so it is a seed.

So in Case B the graph G always has an OST; in particular, (E2) does not occur when k is even.

In every case G has a seed, hence an OST by Lemma 1, or satisfies (E2). This proves Theorem B. ∎

**Corollary.** Let G be a connected graph of even order n ≥ 10 with d(u)+d(v) ≥ n−2 for all distinct nonadjacent u, v. Then G has no OST if and only if G is one of the following:

(a) K_s and K_{n−s} joined by one edge, with s even and 2 ≤ s ≤ n/2;
(b) K_{n/2,n/2} minus a (possibly empty) matching, with n ≡ 0 (mod 4);
(c) K_{n/2−1,n/2+1}, with n ≡ 2 (mod 4).

*Proof.* These graphs satisfy (E1) or (E2), so they have no OST. Conversely, if δ(G) ≥ n/2−1, use Theorem 2.2 of the paper. If δ(G) = k ≤ n/2−2, the proof of Theorem B ends in Case A2. There k is odd, N[l] is a clique of even order k+1, and exactly one edge joins it to Q. Every q ∈ Q not on this edge has d_Q(q) = d(q) ≥ m−1, so it is adjacent to all other vertices of Q. Hence Q is a clique, and G is of type (a) with s = k+1. ∎

## Remarks

1. The proof of Theorem B is an algorithm: build the seed, then repeatedly attach two leaves at a vertex of the tree with two neighbours outside. `construct.cpp` runs it for one vertex l of minimum degree and one admissible choice in each case. It checks that every edge used exists and that the final tree is an odd spanning tree; in Case A2 it checks the bridge and the parity of its sides instead. It succeeded on every connected graph of order 10 satisfying the hypothesis with δ ≤ 3 (`nauty-geng -cq 10 20:45 | ./construct`; the input must be connected), and on random graphs of orders 10, 12, 14, 20, 30 and 50 (`./construct random N 20000 N`). No graph of order 10 with fewer than 20 edges satisfies the hypothesis: if δ ≥ 4 there are at least 20 edges, and if δ = k ≤ 3 the sum of all degrees is at least k+k²+(9−k)(8−k) ≥ 42. A separate program, not included here, confirmed Theorem A on all graphs of order 10 and Theorem B on all graphs of order 12.
2. The hypothesis n ≥ 10 is used in Theorem B only in Cases B3 and B4. For n = 8, Theorem A fails for exactly one graph up to isomorphism, the cubic graph G' of Remark 2.3 of the paper. For δ ≥ 3 this is Remark 2.3. For δ ≤ 2 the choices in Case B4 are not always possible, but a computer check of all connected graphs of order 8 found no further exception.
3. The degree-sum bound n−2 is not optimal for large n: PROOF.md shows that (2/3+ε)n suffices for n ≥ n₀(ε), and that 2n/3 does not suffice for infinitely many n.
