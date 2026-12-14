# Problem 36. A criterion by finite additive-polynomial tests

Put $K=\widehat{\overline{\mathbf F_p((t))}}$, $0<|t|<1$, and let
$D=\{x\in K:0<|x|<1\}$. The [existing proof](Problems23and36.md)
settles the tame-algebraicity tests and gives two exact criteria, formalised in
[the continuous case](../LocalPerfectoid/Shared/TameMain.lean) and
[the abstract case](../LocalPerfectoid/Shared/TameStatements.lean).
Here we reduce the continuous test to finite lists of additive polynomials
and determine the topological size of both possible outcomes. [Additive.lean](../LocalPerfectoid/Questions/Q36/Additive.lean)
proves the criterion and the corresponding test for every positive
strict upper bound on the distance, using coefficients in $\mathbf F_p(x)$.
[FiniteTests.lean](../LocalPerfectoid/Questions/Q36/FiniteTests.lean) clears denominators, and [Minima.lean](../LocalPerfectoid/Questions/Q36/Minima.lean) proves monotonicity, the distance limit and the zero-limit criterion. [Substitution.lean](../LocalPerfectoid/Questions/Q36/Substitution.lean) proves existence on the entire punctured disc. [Density.lean](../LocalPerfectoid/Questions/Q36/Density.lean) works on every open subset of that disc. The density of proper parameters uses the existence of one proper continuous embedding as a hypothesis. The cited Kedlaya–Temkin theorem providing it is external.

## A number attached to the parameter

For $x\in D$ and $N\ge1$, take all nonzero tuples
$(a_0,\ldots,a_N)$ of polynomials in $\mathbf F_p[X]$ of degrees at most $N$.
For each tuple put $P_x(T)=\sum_{i=0}^N a_i(x)T^{p^i}$ and form
$$
 d_N(x)=\min_{a}\ \min_{i:a_i\ne0}
           \left(\frac{|P_x(t)|}{|a_i(x)|}\right)^{1/p^i}.
$$
These are finite tests. No nonzero denominator vanishes since $x$ is
transcendental over the finite field. The numbers decrease weakly with $N$.

**Theorem.** Every $x\in D$ occurs as $f(t)$ for a continuous endomorphism
of $K$. For **every** such endomorphism,
$$
 \operatorname{dist}(t,f(K))=\lim_{N\to\infty}d_N(x),\qquad
 f\text{ is an automorphism}\ \Longleftrightarrow\ \lim_N d_N(x)=0.
$$
Equivalently, for every $m\ge1$ there is a tuple as above with
$|P_x(t)|<\max_i |a_i(x)|\,|t|^{m p^i}$. A single positive lower bound
valid for all tuples certifies failure.

**Proof.** Substitution into Laurent series identifies $\mathbf F_p((t))$
with $\mathbf F_p((x))$, scaling absolute values by the exponent
$\alpha=\log|x|/\log|t|>0$. Extend to algebraic closures inside $K$
using uniqueness of valuation extension over a complete field, then
complete. Conversely every continuous endomorphism has this scaling law,
first on Laurent series and then on the dense algebraic closure. Its
image is closed, algebraically closed and equals the closure of the
elements algebraic over $\mathbf F_p(x)$, by
[the image lemma](../LocalPerfectoid/Shared/TameImage.lean). It is all of
$K$ exactly when it contains $t$.

For a nonzero $P_x$ the inner minimum is the distance from $t$ to the
nearest root of $P_x$. Indeed $P_x(t+Y)=P_x(t)+P_x(Y)$. A root in the
open ball of radius $r$ forces a term of weight strictly greater than
$|P_x(t)|$ at radius $r$. Conversely, if all roots are at distance at
least $r$, expanding the product of linear factors at $t$ bounds every
such weight by $|P_x(t)|$. This works with multiple roots, also when
$t$ itself is a root.

Every element $b$ algebraic over $\mathbf F_p(x)$ is a root of one of
the polynomials being tested. Indeed $b,b^p,b^{p^2},\ldots$ lie in the
finite-dimensional space $\mathbf F_p(x,b)$ over $\mathbf F_p(x)$.
Take a nontrivial linear dependence and clear denominators. Conversely
every root is algebraic. Thus taking the infimum gives exactly the
asserted distance. This explains why no other Taylor indices are needed.

## How much information is necessary?

The automorphism parameters form a dense $G_\delta$ in $D$, and the
proper-embedding parameters form a **dense meagre** subset. Both assertions
hold on each nonempty fixed-norm sphere, in particular for isometries on
the sphere $|x|=|t|$.

Each $d_N$ is continuous on $D$, so the zero-limit locus is a countable
intersection of open sets. It contains the dense set of elements of $D$
algebraic over $\mathbf F_p(t)$. For such an element $x$, the parameter
$t$ is algebraic over $\mathbf F_p(x)$ by transcendence degree one.
Density on each sphere follows because each sphere of positive radius
is open in the ultrametric topology.

For the other direction take a proper continuous embedding $g$ from
[Kedlaya–Temkin, Theorem 1.2](https://arxiv.org/abs/1506.00742) and put
$y=g(t)$. Choose $y_j$ algebraic over $\mathbf F_p(t)$ tending to $y$,
with $|y_j|=|y|$. By the preceding argument there is a continuous
automorphism $\sigma_j$ taking $t$ to $y_j$. All scale by the same
exponent $\alpha=\log|y|/\log|t|$. Thus
$$
 |\sigma_j^{-1}(y)-t|=|y-y_j|^{1/\alpha}\to0.
$$
Each $\sigma_j^{-1}g$ is a proper isometric embedding. Postcompose by an
automorphism taking $t$ to any chosen algebraic parameter in $D$. This
approximates every such parameter by proper-embedding parameters on its
own sphere, proving density. Meagreness follows from the dense
$G_\delta$ assertion. In particular no fixed positive precision in
$f(t)$ decides surjectivity, even with its absolute value prescribed.

## Endomorphisms without continuity

For any set $S$ with $K$ algebraic over $\mathbf F_p(S)$, an abstract
endomorphism $f$ is an automorphism exactly when $K$ is algebraic over
$\mathbf F_p(f(S))$. The image is algebraically closed, proving sufficiency,
and transport of polynomial relations proves necessity. A transcendence
basis works. The [proper embedding fixing $t$](Problems23and36.md)
has the same parameter as the identity, so the loss of the one-parameter
criterion in this category is unavoidable.
