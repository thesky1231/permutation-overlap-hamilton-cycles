# Hamiltonian cycles in permutation overlap graphs

David Feldman’s [MathOverflow question 203562](https://mathoverflow.net/questions/203562/a-digraph-related-to-permutations) asks for the name of the graph, why every Hamiltonian path for four symbols closes, and the asymptotic enumeration of Hamiltonian cycles. The graph is the graph of overlapping permutations. Its underlying directed multigraph is the permutation overlap graph, also called the cluster graph. Ilya Bogdanov and Dima Pasechnik identified the Eulerian interpretation and BEST formula in the original comments. This note gives a logarithmic asymptotic estimate for the number asked for in Question 3. The graph cycles are counted up to cyclic rotation, with reverse direction counted separately when it gives another directed cycle.

**Theorem.** Let $H_n$ be the number of directed Hamiltonian cycles, identified under cyclic rotation. Equivalently, count the cycles starting at a specified $n$-permutation. If $M=(n-1)!$, then

$$
\log H_n=(M-1)\log(n!)+O\!\left(M3^{-(n-1)/3}\log n\right).
$$

In particular $H_n^{1/M}/n!\to1$. The estimate controls the logarithm per vertex. Its error term can grow in absolute value. Realizability over a restricted alphabet is a separate enumeration problem.

The Lean development also gives an explicit bound valid for every $n\ge4$. The magnitude of the error in the displayed logarithmic formula is at most $768 M3^{-(n-1)/3}\log n$. The finite bound and the limit are checked end to end. [Lean proof](Overlap/Enumeration.lean)

## Exact enumeration

Write $m=n-1$. For a tuple of distinct numbers, its pattern is the permutation of its entries’ ranks. Let $D_n$ have the $M$ patterns of length $m$ as vertices, with a distinct arc for each pattern of length $n$. The arc runs from its prefix pattern to its suffix pattern. Keep loops and distinguish parallel arcs. There are $n$ outgoing arcs at each vertex, one for each possible rank of the appended number, and $n$ incoming arcs, one for each possible rank of the prepended number.

The graph in the question is the line digraph of $D_n$. A Hamiltonian path there is an open or closed Euler trail here. Since the full arc set has equal in- and outdegrees at every vertex, an Euler trail using all arcs must be closed. Thus the observation holds for every $n$.

Let $A$ be the adjacency matrix counting arc multiplicities, and let $P=A/n$. One can reach any target pattern from any initial pattern in $m$ steps. To do so, regard the current numerical entries as distinct real labels. At step $j$, insert a label with the desired rank among the $j-1$ already introduced labels, as specified by the target pattern’s first $j$ entries. Every such gap contains a choice whose rank among all $m$ current entries is admissible. After $m$ steps only the introduced labels remain. It follows also that every entry of $P^m$ is at least $n^{-m}$.

Let $\tau$ be the number of in-arborescences at the tail $r$ of a fixed arc. The BEST count for an Euler tour starting with this fixed arc is $\tau((n-1)!)^M$. Indeed, the last exits at vertices other than $r$ form a spanning in-arborescence. Conversely, order departing arcs with each tree arc last, except at $r$, where the fixed arc comes first. Following those local orders traverses every arc. A premature stop can only occur at $r$ by balance. If some vertex still has unused outgoing arcs, its last-exit arc is unused, so the set of vertices with unused outgoing arcs is closed under the tree successor and must contain $r$, a contradiction. This gives exactly $((n-1)!)^M$ orders per arborescence. The fixed starting arc is the fixed starting vertex in the line digraph, so the formula counts unrooted directed cycles once each.

The directed matrix-tree theorem identifies $\tau$ with the principal cofactor of $nI-A$ at $r$. All principal cofactors agree because $nI-A$ has row and column sum zero and one-dimensional nullspace. In particular for the eigenvalues $1,\lambda_2,\ldots,\lambda_M$ of $P$, with algebraic multiplicity,

$$
M\tau=n^{M-1}\prod_{i=2}^{M}(1-\lambda_i).
$$

This also follows by comparing the coefficient of $x$ in $\det(xI+nI-A)$ from principal minors and eigenvalues.

## Return probabilities

Put $J_{pq}=1/M$ and $\delta=M/n^m$. For $n\geq3$, the entrywise lower bound on $P^m$ gives $P^m=\delta J+(1-\delta)Q$ with $Q$ doubly stochastic. The space of vectors with coordinate sum zero is invariant under $P$ and $Q$, and $J$ vanishes on it. Every eigenvalue of a stochastic matrix has absolute value at most one by the maximum-coordinate bound. Thus $|\lambda_i|^m\leq1-\delta$ for $i\geq2$. This gives simplicity of eigenvalue one, convergence of the scalar logarithm series for the nontrivial eigenvalues, and

$$
\log\tau=(M-1)\log n-\log M-\sum_{k\geq1}\frac{\operatorname{tr}(P^k)-1}{k}.
$$

The equality uses $\log|1-z|=-\Re\sum_{k\geq1}z^k/k$ for $|z|<1$, and $\operatorname{tr}(P^k)=\sum_i\lambda_i^k$ by triangularization over the complex numbers. It also gives the geometric bound

$$
|\operatorname{tr}(P^k)-1|\leq M\exp(-\delta\lfloor k/m\rfloor).
$$

There are two additional estimates. Assume $m\geq3$ and put $K=\lfloor m/3\rfloor$.

**Short returns.** For $1\leq k\leq K$, a return to the same pattern shifts the surviving original entries by $k$ positions. Whenever $i,i+k,i+2k$ lie in the original window, the sign of the comparison between positions $i$ and $i+k$ in the final window equals the sign of the original comparison between $i+k$ and $i+2k$, because both entries in the final comparison are survivors. The final pattern equals the initial one, so the comparison between original positions $i$ and $i+k$ must have that same sign. Therefore the entries in each chain of positions in a single residue class modulo $k$ are strictly monotone. The chains have lengths $r_1,\ldots,r_k$, all at least three. Under a uniform initial permutation, the induced relative orders on disjoint position sets are independent uniform orders. One can see this by representing ranks with independent continuous labels at the original positions. The fraction of initial patterns permitting any return is at most $\prod_j 2/r_j!$. For $r\geq3$, $2/r!\leq3^{-r/3}$ by equality at three and induction. Hence

$$
0\leq \operatorname{tr}(P^k)/M\leq 3^{-m/3}\qquad (1\leq k\leq K).
$$

**Spread after $K$ steps.** More generally, for $1\leq k\leq m$, fix any initial and final pattern and consider the $j$-th insertion in a proposed $k$-step path. The $m-k$ original entries that survive until the end and the preceding $j-1$ new entries are already present. The terminal pattern specifies exactly one gap among those surviving entries for the label inserted at step $j$. Among the current $m$ entries, there are $k-j+1$ old entries that do not survive, including the entry being deleted on this step. Only those can subdivide the specified gap. Thus at most $k-j+2$ of the $n$ outgoing arc choices can lead to the fixed terminal pattern. Multiply the conditional bounds to obtain

$$
\max_{p,q}(P^k)_{pq}\leq\frac{(k+1)!}{n^k}.
$$

For all later steps the largest entry cannot increase, since every row of $P$ gives a convex combination of rows of the previous power. At $k=K$, call the displayed bound $b$. Among the factors from 2 to $K+1$, exactly $\lfloor(K+1)/2\rfloor-1$ are at most $(K+1)/2$. Hence

$$
b\leq ((K+1)/n)^K 2^{-\lfloor (K+1)/2\rfloor+1}
  =O(3^{-m/3} 2^{-m/6}).
$$

Here $(K+1)/n\leq (1+2/n)/3$ and $K\geq m/3-1$.

## Summing the return estimates

Let $L=\left\lceil(2\log M+1)/\delta\right\rceil$ and $R=mL$. On dividing the logarithmic correction by $M$, the portion $1\leq k\leq K$ is bounded by

$$
(3^{-m/3}+1/M)(1+\log K).
$$

The portion $K<k<R$ is at most $(b+1/M)(1+\log R)$. Since $\delta\geq n^{-m}$, we have $\log R=O(n\log n)$. Finally, group $k\geq R$ according to $\ell=\lfloor k/m\rfloor$. For each $\ell$ there are $m$ terms of size at most $e^{-\delta\ell}/(m\ell)$. The tail is at most

$$
\frac{e^{-\delta L}}{L(1-e^{-\delta})}\leq\frac{2 e^{-\delta L}}{L\delta}=O(M^{-2}),
$$

using $0<\delta\leq1$. Consequently the normalized correction is $O(3^{-m/3}\log n)$. Inserting the BEST factor gives $(M-1)\log n+(M-1)\log M=(M-1)\log(n!)$ as the main term.

## Sources and checks

- Feldman’s [original post and comments](https://mathoverflow.net/questions/203562/a-digraph-related-to-permutations) report $13,063,680$ paths with a fixed start at $n=4$. The companion exact checker produces this count after preserving the arc multiplicities, with $\tau_4=280$. It also gives $H_2=1$ and $H_3=8$.
- The line-digraph framing uses the relative-pattern permutation graph of [Chung, Diaconis and Graham](https://mathweb.ucsd.edu/~ronspubs/92_06_universal_cycles.pdf). The overlap multigraph appears in [Borga and Penaguiao](https://doi.org/10.5802/alco.135) and is called the cluster graph by [Kitaev, Potapov and Vajnovszki](https://arxiv.org/abs/1707.06110). [Asplund and Fox](https://arxiv.org/abs/1609.02210) enumerate short cycles and investigate which vertices lie on closed walks. The return-probability bounds here address spanning Hamiltonian cycle counts as the pattern length grows.
- The trace-series method is classical for spanning-tree asymptotics. See [Lyons, Asymptotic Enumeration of Spanning Trees](https://arxiv.org/abs/math/0212165). The directed calculation and convergence are given explicitly above.

- Richard Stanley also reports the exact count for $n=5$ and larger finite cases in the original comments. The checker verifies his $n=5$ factorization as an independent numerical benchmark.
