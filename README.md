# Odd spanning trees under a degree-sum condition

An odd spanning tree is a spanning tree in which every vertex has odd degree. Chen, Zhang and Li ([arXiv 2612.42630](https://arxiv.org/abs/2612.42630), Problem 6.1) ask: if G is connected, of even order n ≥ 10, with d(u)+d(v) ≥ n−2 for all nonadjacent u, v, and has no odd spanning tree, must G be bipartite with both parts even, or have a bridge leaving two components of even order?

Results ([PROOF.md](PROOF.md)):

- **Yes for all sufficiently large n**, already under d(u)+d(v) ≥ (2/3+ε)n for any fixed ε > 0.
- The constant 2/3 is best possible: for even m the union of K_{m+1} and K_{m,m} sharing one vertex has order 3m, minimum degree m, is not one of the two exceptions and has no odd spanning tree.
- Yes for n = 10, by exhaustive computation (even with n−3 in place of n−2).

Not covered: 12 ≤ n < n₀. The proof gives no explicit n₀, so Problem 6.1 is not fully settled.

## Reproduce

    python3 example.py                      # Proposition 3, m = 2 and 4
    g++ -O2 -o search search.cpp
    nauty-geng -cq 10 14:45 | ./search 3    # n = 10, degree sum >= n-3; a few minutes at most on one core

Expected: no line starting with `CONTRE`; 21 graphs without odd spanning tree, all 21 exceptional. (`nauty-geng -cq 10 9:13 | ./search 3` finds no graph satisfying the hypothesis.)

## Caveats

Found and written with AI assistance; checked by two separate AI reviews, not by a human referee. The first found no serious error and asked for some passages (mainly Claim 7 and Proposition 3) to be rewritten. The second checked the rewritten text, found no error in the proof, and supplied clearer wording for Claim 7, the remark after Proposition 3, and a fix to `search.cpp`, whose earlier version did not test the parity of the parts of a bipartite graph (the n = 10 result is unchanged after rerunning). That new wording was in turn rechecked only by the AI session that wrote the first version. Novelty is presumed only: arXiv, GitHub code search and the web were searched on 30 December 2026.

Cyrus White (whiteshade15)
