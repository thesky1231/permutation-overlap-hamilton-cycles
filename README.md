# Hamiltonian cycles in permutation overlap graphs

A directed edge joins two permutations when the last $n-1$ entries of the first have the same relative order as the first $n-1$ entries of the second. Let $H_n$ count directed Hamiltonian cycles up to cyclic rotation. This repository gives a **Lean-verified logarithmic asymptotic for $H_n$**, answering the third part of David Feldman's 2015 question. [Original question and discussion](https://mathoverflow.net/questions/203562/a-digraph-related-to-permutations)

Put $M=(n-1)!$. For every $n\ge4$, the error satisfies

$$
\bigl|\log H_n-(M-1)\log(n!)\bigr|\le 768\,M\,3^{-(n-1)/3}\log n.
$$

Consequently $H_n^{1/M}/n!\to1$. The finite inequality, the big-O estimate, and the limit are proved for the actual cycle-counting function. In Lean, the argument of `HamiltonianCount` is $m=n-1$. [Final Lean theorems](Overlap/Enumeration.lean) · [Graph and counting convention](Overlap/Graph.lean) · [Mathematical exposition](Proof.md)

## Proof

Ilya Bogdanov and Dima Pasechnik identified the Euler-tour construction and the BEST theorem in the original discussion. For the directed overlap multigraph on $m$-patterns, a fixed starting arc removes rotational ambiguity. The proof counts tours using rooted trees and the order in which each vertex uses its outgoing arcs. Matrix-tree then expresses the rooted tree count as a determinant. Parallel arcs retain their distinct permutation labels. [Tour correspondence](Overlap/EulerTours.lean) · [BEST bijection](Overlap/Best.lean) · [Directed matrix-tree formula](Overlap/MatrixTree.lean)

For a short return, the surviving positions are monotone in each residue class. For longer walks, conditioning on their final pattern restricts the ranks available at successive insertions. A length-$m$ walk between any two patterns gives the final mixing estimate. These bounds control the full trace series with the explicit constant 768. [Short returns](Overlap/SharpTransition.lean) · [Insertion-rank bound](Overlap/SpreadUpper.lean) · [Mixing](Overlap/Mixing.lean) · [Combined error estimate](Overlap/Correction.lean)

The centered transition matrix has all eigenvalues strictly inside the unit disk. Polynomial factorization gives the logarithmic determinant series with algebraic multiplicities, including for matrices without an eigenbasis. Elementary matrix operations identify its determinant with the cofactor in the tour count. [Spectral gap](Overlap/SpectralGap.lean) · [Logarithmic determinant](Overlap/SpectralTrace.lean) · [Cofactor identity](Overlap/TreeSpectral.lean)

## Reproduce the checks

With Lean's `elan` toolchain manager and Python 3.8 or later installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
python verify.py
```

The project pins Lean 4.33.1 and mathlib. The build prints the axiom dependencies for the final theorems. The Python script independently enumerates directed cycles at $n=2,3$ and computes every root cofactor for $n=2,3,4,5$ using exact integer determinants. It recovers Feldman's 13,063,680 cycles at $n=4$ and Richard Stanley's factorization at $n=5$. [Exact checker](verify.py)

## Provenance

Published by [@thesky1231](https://github.com/thesky1231) with OpenAI Codex assistance in developing the argument, writing the exposition, formalizing the proofs and running the checks. The research note has not undergone external peer review. Prior work and its relation to the estimate are described in the [exposition](Proof.md).
