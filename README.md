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
- A short returning window must be monotone along each residue chain. Counting independent disjoint triples gives a finite bound of $m!/3^{\lfloor m/6\rfloor}$ on the patterns satisfying the return comparisons for $1\le k\le m/3$. [Short returns](Overlap/Returns.lean)

- Reordering entire residue classes proves the sharper bound $3^m |S|^3 \le (m!)^3$ for the set of initial patterns that can return. A nonzero matrix power entry supplies a walk with labelled arcs when its nonzero one-step entries have such labels. [Sharp estimate](Overlap/ReturnsSharp.lean) · [Walk-to-trace argument](Overlap/ReturnsGraph.lean)
- Any two $m$-patterns are connected by an explicitly constructed walk of length $m$. With $P$ the uniform labelled-arc transition matrix, this gives $(P^m)_{ij} \ge (m+1)^{-m}$ for all $i,j$. [Reachability and transition lower bound](Overlap/Spread.lean)
- The determinant of a reduced directed Laplacian counts choices of one outgoing arc from each nonroot that lead to the root. The proof works for distinct parallel arcs. [Directed matrix-tree theorem](Overlap/MatrixTree.lean)

- For the actual transition matrix, the normalized trace is at most $3^{-m/3}$ for $1\le k\le m/3$. This theorem requires no assumptions on the matrix. [Short-return theorem for the graph](Overlap/SharpTransition.lean)
- Directed Hamiltonian cycles are in bijection with Euler tours starting at any specified labelled arc. [Fixed-start Euler tours](Overlap/EulerTours.lean)

- Short, intermediate and long returns yield a convergent trace series for the actual overlap graph. For $m\ge3$, the normalized correction has magnitude at most $768\,3^{-m/3}\log(m+1)$. [Combined error estimate](Overlap/Correction.lean) · [Intermediate walks](Overlap/SpreadUpper.lean) · [Mixing](Overlap/Mixing.lean)
- The nontrivial spectrum lies inside the complex unit disk after removing the uniform direction. The graph's own Laplacian cofactor counts rooted trees with its actual arc labels. [Spectral gap](Overlap/SpectralGap.lean) · [Rooted cofactors](Overlap/Cofactor.lean)

- The last-exit construction and its inverse prove the BEST count $H_{m+1}=\tau_m(m!)^{m!}$ for this graph. A separate theorem proves the logarithmic determinant trace series for complex matrices whose eigenvalues lie inside the unit disk, including matrices without an eigenbasis. [BEST formula](Overlap/Best.lean) · [Determinant trace series](Overlap/SpectralTrace.lean)

## Provenance

Published by [@thesky1231](https://github.com/thesky1231) with OpenAI Codex assistance in developing the proof, writing the exposition, formalizing lemmas, and performing computational checks. The research note has not undergone external peer review.
