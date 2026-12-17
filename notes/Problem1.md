# Problem 1. Uniform Banach fields

**Theorem.** Let $A$ be a commutative nonarchimedean Banach ring whose underlying ring is a field. If its norm is topologically equivalent to a power-multiplicative norm, a multiplicative nonarchimedean norm induces its topology.

Kedlaya proved the result over a nondiscretely valued ground field in [*On commutative nonarchimedean Banach fields*, Theorem 3.7](https://arxiv.org/abs/1602.09004). We use the idea there of a convergent product whose limit vanishes at one point of the Berkovich spectrum and stays nonzero at another. The key step is to search for a lower bound against **all small perturbations**. With this bound, integer powers of a single scalar suffice to construct the factors.

## 1. Normalise the spectrum

The trivial absolute value works for the discrete topology. Otherwise let $s$ be a compatible power-multiplicative norm and choose $u\ne0$ so small that $s(b)<1$ whenever $\|b\|\le\|u\|$ in the original norm. Put $\pi=u^{-1}$. Let $X$ be the Berkovich spectrum for $s$. The spectral formula gives

$$
  s(a)=\lim_{n\to\infty}s(a^n)^{1/n}=\max_{\alpha\in X}\alpha(a).
$$

Here $X$ is nonempty and compact, and evaluation at each $a$ is continuous. See [Kedlaya, §2, formula (2.1.1)](https://arxiv.org/pdf/1602.09004#page=3). Each $\alpha$ has trivial kernel. It is nonarchimedean since $\|nu\|\le\|u\|$ gives $\alpha(n)\alpha(u)\le s(nu)<1$ for all natural numbers $n$. Hence $s$ is itself nonarchimedean.

We have $\alpha(\pi)>1$ for all $\alpha$. Define

$$
  v_\alpha(a)=\alpha(a)^{\log 2/\log \alpha(\pi)},\qquad
  N(a)=\max_{\alpha\in X} v_\alpha(a).
$$

Each $v_\alpha$ is a nonarchimedean absolute value satisfying $v_\alpha(\pi)=2$. The maximum exists by continuity in $\alpha$. It defines a submultiplicative ultrametric norm.

Both $s$ and $N$ have the same open unit ball $U$. Indeed each maximum is attained, and the positive powers preserve strict comparison with one. Thus $u^n U$ forms a neighbourhood basis of zero for both topologies. For $s$, these open sets lie in balls of radii $s(u)^n\to0$. For $N$, they are exactly the balls of radii $2^{-n}$. Since all the metrics are translation invariant and compatible with the original topology, their Cauchy sequences agree. Thus $N$ is complete.

We prove that all the $v_\alpha$ agree, so $N$ itself is multiplicative.

## 2. A uniform lower bound under perturbation

Write $m(f)=\min_{\alpha\in X} v_\alpha(f)$. It is positive for $f\ne 0$. Suppose that $v_i(a)<v_h(a)$ for some $i,h\in X$ and $a\in A$. Choose $d$ so large that $(v_h(a)/v_i(a))^d>4$. Then $f_0=a^d$ satisfies $v_h(f_0)>4m(f_0)$.

**Claim.** Some $f$ with $v_h(f)>4m(f)$ satisfies

$$
  N(g-f)\le 4m(f) \quad\Longrightarrow\quad m(g)\ge m(f)/2. \tag{1}
$$

Otherwise we can repeatedly choose $f_{i+1}$ with $N(f_{i+1}-f_i)\le 4m(f_i)$ and $m(f_{i+1})<m(f_i)/2$. The ultrametric inequality keeps $v_h(f_i)$ constant, so this construction continues. The differences tend geometrically to zero and the sequence converges to some $b$ with $v_h(b)=v_h(f_0)>0$. But then $N(f_i-b)<m(b)$ eventually, forcing $v_\alpha(f_i)=v_\alpha(b)$ simultaneously for every $\alpha$. This contradicts $m(f_i)\to0$.

## 3. Rational factors

Fix $f$ as in (1), abbreviate $m=m(f)$, and choose $\ell$ attaining the minimum. For $n\ge0$ set $k_n=4^n$ and choose $\lambda_n=\pi^{j_n}$ for an integer $j_n$ such that

$$
  2m^{k_n}\le 2^{j_n}\le4m^{k_n}.
$$

Define

$$
  d_n=\frac{\lambda_n f}{f^{k_n}},\qquad g_n=f-d_n,\qquad x_n=\frac{f}{g_n}.
$$

At each point we have $v_\alpha(d_n)\le4m$, so (1) gives $m(g_n)\ge m/2>0$. Fix a point, denote its absolute value by $v$, and write $r=v(f)/m\ge1$ and $R_n=r^{k_n}$. We have

$$
  \frac{2}{R_n}\le\frac{v(d_n)}{v(f)}\le \frac{4}{R_n}.
$$

Consequently $v(x_n-1)=v(d_n/g_n)\le8$, hence $v(x_n)\le8$ as well. More precisely,

* If $R_n\le3/2$, then $v(d_n)>v(f)$ and $v(x_n)\le3/4$.
* If $R_n>4$, then $v(d_n)<v(f)$, $v(x_n)=1$ and $v(x_n-1)\le4/R_n$.

At each point there is at most one intermediate index, since $R_{n+1}=R_n^4$ and $(3/2)^4>4$. In particular any finite product over distinct indices has value at most $8$ at every point.

## 4. Uniform convergence

Set $y_n=\prod_{j<n}x_j$. For every $L\ge0$ and $n\ge2L+1$, we claim

$$
  N(y_{n+1}-y_n)\le64(3/4)^L.
$$

At a point with $R_L\le3/2$, each of the first $L$ factors has value at most $3/4$. The remaining product has value at most $8$. Multiplication by $x_n-1$ gives the stated estimate.

At any other point, $R_n>4$ and

$$
  R_n=R_L^{4^{n-L}}\ge(3/2)^L.
$$

Here $v(y_n)\le8$ and $v(x_n-1)\le4(2/3)^L$, which also suffices. This proves the uniform bound.

Completeness and the ultrametric inequality give a limit $y\in A$. At $\ell$ every factor has value at most $3/4$, hence $v_\ell(y)=0$. At $h$ all factors have value one, so $v_h(y)=1$. These two conclusions are incompatible on a field. This proves the theorem.

## Lean correspondence

* [UniformNormalize.lean](../LocalPerfectoid/Questions/Q01/UniformNormalize.lean), [UniformSup.lean](../LocalPerfectoid/Questions/Q01/UniformSup.lean), [UniformMetric.lean](../LocalPerfectoid/Questions/Q01/UniformMetric.lean) and [UniformChange.lean](../LocalPerfectoid/Questions/Q01/UniformChange.lean) handle the change of norm.
* [UniformPerturb.lean](../LocalPerfectoid/Questions/Q01/UniformPerturb.lean) proves (1).
* [UniformFactor.lean](../LocalPerfectoid/Questions/Q01/UniformFactor.lean) chooses the scalars and constructs the rational factors.
* [UniformProduct.lean](../LocalPerfectoid/Questions/Q01/UniformProduct.lean) proves uniform convergence and the contradiction in `ScottishBookUniform.rigidity`.
* [UniformMain.lean](../LocalPerfectoid/Questions/Q01/UniformMain.lean) deduces `LocalPerfectoid.ScottishBook.problem1` with equality of topologies and completeness for the resulting norm.
* [UniformStatements.lean](../LocalPerfectoid/Questions/Q01/UniformStatements.lean) checks the standalone statement and proves nontriviality for nondiscrete fields. [UniformHuber.lean](../LocalPerfectoid/Questions/Q01/UniformHuber.lean) also deduces the result from boundedness of the power-bounded elements.
