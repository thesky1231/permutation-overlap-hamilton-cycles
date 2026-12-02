# Hamiltonian cycles in permutation overlap graphs

A directed edge connects two permutations when the last $n-1$ entries of the first have the same relative order as the first $n-1$ entries of the second. Let $H_n$ count directed Hamiltonian cycles up to rotation. The research note addresses David Feldman's 2015 question about the growth of $H_n$. [Original question and discussion](https://mathoverflow.net/questions/203562/a-digraph-related-to-permutations)

Writing $M=(n-1)!$, the estimate in the note is

$$
\log H_n=(M-1)\log(n!)+O\bigl(M\,3^{-(n-1)/3}\log n\bigr).
$$

In particular, $H_n^{1/M}/n!$ tends to one. The proof counts Euler tours in the overlap multigraph, then bounds the probability of a return to the starting pattern at three ranges of walk length. Ilya Bogdanov and Dima Pasechnik identified the Euler-tour and BEST-theorem steps in the original discussion. The note develops the return estimates and gives the sources used. [Read the mathematical argument](Proof.md)

## Verification

The Python checker uses exact integer determinants, checks all root cofactors for sizes two through five, and independently enumerates directed Hamiltonian cycles at sizes two and three. At size four it recovers Feldman's 13,063,680 cycles. At size five it recovers Richard Stanley's published factorization. Run `python verify.py` with Python 3.8 or later. [Checker](verify.py)

The Lean project uses Lean 4.33.1 and a pinned mathlib revision. Run `lake exe cache get` and `lake build` from this directory. The Lean source defines the rotations convention by fixing the starting vertex. It also states the exact logarithmic estimate as a proposition. The complete asymptotic argument currently has a written proof. The following steps compile with Lean's kernel.

- The deletion and insertion maps on ranked permutations are inverse in each endpoint fiber. Every overlap multigraph vertex has exactly $n$ incoming and $n$ outgoing arcs. Equality of endpoint patterns is equivalent to the comparisons in Feldman's graph. [Graph and count definitions](Overlap/Graph.lean)
- A short returning window must be monotone along each residue chain. Counting independent disjoint triples gives a finite bound of $m!/3^{\lfloor m/6\rfloor}$ on the patterns satisfying the return comparisons for $1\le k\le m/3$. The written proof uses the sharper exponent $m/3$. [Short returns](Overlap/Returns.lean)

## Provenance

Published by [@thesky1231](https://github.com/thesky1231) with OpenAI Codex assistance in developing the proof, writing the exposition, formalizing lemmas, and performing computational checks. The research note has not undergone external peer review.
