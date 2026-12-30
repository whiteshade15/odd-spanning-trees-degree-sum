# Odd spanning trees under a degree-sum condition

An odd spanning tree is a spanning tree in which every vertex has odd degree. Chen, Zhang and Li ([arXiv 2612.42630](https://arxiv.org/abs/2612.42630), Problem 6.1) ask: if G is connected, of even order n ≥ 10, with d(u)+d(v) ≥ n−2 for all distinct nonadjacent u, v, and has no odd spanning tree, must G be bipartite with both parts even, or have a bridge leaving two components of even order?

## Results

1. **Yes, for every even n ≥ 10** ([FULL.md](FULL.md)). The graphs without odd spanning tree are exactly: two complete graphs of even order joined by one edge; K_{n/2,n/2} minus a matching if 4 divides n; K_{n/2−1,n/2+1} if n ≡ 2 (mod 4).
   - The case of minimum degree at least n/2−1 is Theorem 2.2 of Chen, Zhang and Li, and is used here as stated.
   - The new case, minimum degree at most n/2−2 (Theorem B), has a short proof, checked in Lean 4: `lean/OddTrees.lean`, theorem `OddTrees.theoremB`.
2. **For large n a weaker condition is enough** ([PROOF.md](PROOF.md)): d(u)+d(v) ≥ (2/3+ε)n for n ≥ n₀(ε), with no explicit n₀. The constant 2/3 is best possible. This part is not formalised.

## Reproduce

    g++ -O2 -w -o construct construct.cpp
    nauty-geng -cq 10 20:45 | ./construct   # Theorem B on every graph of order 10 it applies to
    ./construct random 30 20000 30          # random graphs of order 30
    (cd lean && lake exe cache get && lake build)   # Lean check; prints the axioms used; downloads several GB

    python3 example.py                      # PROOF.md, Proposition 3, m = 2 and 4
    g++ -O2 -o search search.cpp
    nauty-geng -cq 10 14:45 | ./search 3    # order 10, degree sum >= n-3

Expected: no line starting with `FAIL` or `CONTRE`; the last command reports 21 graphs without odd spanning tree, all exceptional. The Lean file uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

What Lean does not cover: Theorem 2.2 of the preprint, the deduction of Theorem A and of the explicit list, the fact that exceptional graphs have no odd spanning tree, and PROOF.md.

## Caveats

Found and written with AI assistance; checked by separate AI reviews, not by a human referee. The reviews found no error in the proofs. They asked for clarifications, which were applied, and found a missing parity test in `search.cpp`, which was fixed without changing the result. The final wording of Claim 7 in PROOF.md was supplied by a reviewer and rechecked only by the AI session that wrote the first version. Novelty is presumed only: arXiv, GitHub and the web were searched on 30 December 2026.

Cyrus White (whiteshade15)
