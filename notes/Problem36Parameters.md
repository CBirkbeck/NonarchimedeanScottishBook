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
[FiniteTests.lean](../LocalPerfectoid/Questions/Q36/FiniteTests.lean) clears denominators, and [Minima.lean](../LocalPerfectoid/Questions/Q36/Minima.lean) proves monotonicity, the distance limit and the zero-limit criterion. [Substitution.lean](../LocalPerfectoid/Questions/Q36/Substitution.lean) proves existence on the entire punctured disc. [Density.lean](../LocalPerfectoid/Questions/Q36/Density.lean) works on every open subset of that disc. [Proper.lean](../LocalPerfectoid/Questions/Q36/Proper.lean) constructs a proper isometric embedding and supplies the input for unconditional density.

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

For the other direction take the proper isometric embedding $g$ constructed below and put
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

## Constructing a proper self-embedding inside the given field

The existence assertion is [Kedlaya–Temkin, Theorem 1.2](https://arxiv.org/abs/1506.00742).
Here is a direct construction using the finite tests above. We use
a diagonal choice of exponents and an estimate from the coefficient of
order $p$. We work entirely inside $K$. Put $s=|t|$ and enumerate all
elements algebraic over $\mathbf F_p(t)$ as $a_0,a_1,\ldots$.
Set $b_0=0$, $P_0=X$ and $x_0=t$. Choose
$$
 b_{n+1}\in\{p b_n+n+2,\ p b_n+n+3\},\qquad
 d_n=p^2 b_n+1,\qquad P_{n+1}=P_n^p+X^{d_{n+1}}.
$$
We maintain
$$
 |P_n(t)-a_i^{p^n}|\ge s^{d_n}\quad(i<n),\qquad
 |x_n|=s,\quad P_n(x_n)=t^{p^n}.
$$
To exclude $a_n$, choose the exponent so that
$s^{d_{n+1}}\ne |P_n(t)-a_n^{p^n}|^p$. At most one choice is
forbidden. The ultrametric equality for summands of distinct norms
gives the new inequality. Earlier inequalities persist because
$d_{n+1}>p d_n$. By induction $b_n+n+4\le4p^n$, hence
$d_n\le(4p^2+1)p^n$. See [Avoid.lean](../LocalPerfectoid/Questions/Q36/Avoid.lean).

For the root step, $P_n'=X^{p^2 b_n}$. The Taylor coefficient of order
$p$ of $X^{d_{n+1}}$ is zero in characteristic $p$, since
$(X+x)^{d_{n+1}}=(X+x)((X+x)^{b_{n+1}})^{p^2}$.
Thus in the expansion of $P_{n+1}-t^{p^{n+1}}$ around $x_n$, the
coefficient of order $p$ is $P_n'(x_n)^p$, whereas the constant term
has norm $s^{d_{n+1}}$. The strict inequality
$$
              d_{n+1}> p^2 b_n p+(n+2)p
$$
and the Taylor root test give a root $x_{n+1}$ within $s^{n+2}$ of
$x_n$. In particular $|x_{n+1}|=s$. This proves convergence to a
parameter $u$ of the same norm. See [Perturb.lean](../LocalPerfectoid/Questions/Q36/Perturb.lean),
[MoveRoot.lean](../LocalPerfectoid/Questions/Q36/MoveRoot.lean) and
[Stage.lean](../LocalPerfectoid/Questions/Q36/Stage.lean).

Each $x_n$ is algebraic over $\mathbf F_p(t)$, so there is an isometric
automorphism $e_n$ with $e_n(t)=x_n$. For $y_n=e_n^{-1}(t)$ we have
$y_n^{p^n}=P_n(t)$, hence
$$
                 |y_n-a_i|\ge s^{4p^2+1}\quad(n>i).
$$
Put $r=s^{4p^2+1}$. If a finite test at $u$ succeeded at radius $r$,
the same row would succeed at all sufficiently late $x_n$ by openness.
Pulling back by $e_n$ would give one fixed nonzero additive polynomial
over $\mathbf F_p(t)$ with a root within $r$ of every late $y_n$.
All its finitely many roots occur in the enumeration, a contradiction.
This argument only uses convergence at the parameter and makes no
compactness assertion about the automorphisms. It gives an isometric
substitution $g(t)=u$ with $\operatorname{dist}(t,g(K))\ge r$.
See [Limit.lean](../LocalPerfectoid/Questions/Q36/Limit.lean) and
[Proper.lean](../LocalPerfectoid/Questions/Q36/Proper.lean).

### The optimal supremum

[Distance.lean](../LocalPerfectoid/Questions/Q36/Distance.lean) proves
that the supremum of $\operatorname{dist}(t,f(K))$ over proper isometries
that are field endomorphisms equals $s$. The upper bound follows from
$0\in f(K)$. Fix $0<\rho<s$ and let $\delta=\operatorname{dist}(t,g(K))>0$.
Choose $x$ with $|t-g(x)|<\delta s/\rho$. Multiplication by
$g(t/(t-g(x)))$ scales $t-g(x)$ to a point $y$ of norm $s$ whose
distance to $g(K)$ is at least $\rho$. Approximate $y$ to within
$\rho$ by a point $z$ algebraic over $\mathbf F_p(t)$. It still has
norm $s$ and distance at least $\rho$ from $g(K)$. An isometric
automorphism $e$ sending $t$ to $z$ now gives the desired embedding
$e^{-1}g$. This is a supremum assertion.

## Endomorphisms without continuity

For any set $S$ with $K$ algebraic over $\mathbf F_p(S)$, an abstract
endomorphism $f$ is an automorphism exactly when $K$ is algebraic over
$\mathbf F_p(f(S))$. The image is algebraically closed, proving sufficiency,
and transport of polynomial relations proves necessity. A transcendence
basis works. The [proper embedding fixing $t$](Problems23and36.md)
has the same parameter as the identity, so the loss of the one-parameter
criterion in this category is unavoidable.
