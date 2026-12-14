# A stably uniform counterexample to perfectoid descent

**Problem 2 of the Nonarchimedean Scottish Book. Mathematical proof for review.**

**Theorem.** For every prime $p$, there is a complete, Hausdorff, stably
uniform Tate domain $A$ over $K=\mathbf C_p$, with an element $u\in A$, such
that the two completed Laurent localisations
$$
 A\langle u\rangle,\qquad A\langle u^{-1}\rangle
$$
and their intersection are perfectoid, but $A$ is not perfectoid.
Both opens and their intersection are nonempty. In particular
$\operatorname{Spa}(A,A^\circ)$ is a sheafy affinoid adic space which
is a perfectoid space, although its ring of global functions is not
perfectoid. The example uses countably many variables.

The construction also gives the sharp splitting loss for the two opens.
With the spectral norms and $|p|=p^{-1}$, the optimal constant is
$p^{p/(p-1)}$. In contrast, on the **tilts of the same charts** the
difference map has dense proper image. This is how the example avoids
the positive descent argument in characteristic $p$.

[Lean now proves the negative answer](../LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean)
at every prime. The [Lean proof guide](Problem2Lean.md) gives a direct
variant using two successive roots. [BinomialCarry.lean](../LocalPerfectoid/Questions/Q02/BinomialCarry.lean)
also checks the two coefficient identities in §§3–4 below.
The particular tilted construction and the optimal splitting constant
in this note remain a mathematical argument for review. The question
about small lifting constants is discussed in
[Kedlaya–Liu, Remark 3.6.27](https://arxiv.org/abs/1301.0792).
We use the tilting equivalence and rational localisation theorem of
[Scholze, Theorems 5.2 and 6.3](https://arxiv.org/abs/1111.4914)
and the [Buzzard–Verberkmoes sheaf theorem, Theorem 7](https://arxiv.org/abs/1404.7020).

**Idea of the proof.** Start with a disc and an annulus whose common
circle has functions that cannot be written as differences. For each
monomial on that circle introduce an invertible variable on each side.
Change the identification of the two variables on the circle, in the
tilt, so that the constant coefficient in the new variable still detects
the old obstruction. After untilting, the difference of the variables
has a prescribed leading term. Repeating this for monomials involving
the newly introduced variables gives a bounded splitting on the entire
overlap. We recover the two charts from their equaliser by a second
argument using the rational graph equations.

## 1. The three algebras

Write $G=\mathbf Z[1/p]$, $G_+=G\cap[0,\infty)$ and $R=p$.
For a countable set $I$ to be specified, use the following monomials and
weights. In each row complete their finite $K$-linear combinations in
the weighted Gauss norm. The multi-index $e\in G^{(I)}$ has finite support.
All variables have their indicated compatible roots.
$$
\begin{array}{c|c|c|c}
 &\text{monomial}&(a,b)&\text{weight}\\ \hline
 B&u^a v^b w^e&G_+\times G_+&1\\
 C&u^a y^b W^e&G\times G_+&R^{\max(a,0)}\\
 D&u^a v^b w^e&G\times G_+&1
\end{array}
$$
Thus $u$ runs over the closed unit disc in $B$, the annulus $[1,R]$
in $C$, and the unit circle in $D$. The $w$ and $W$ variables are
invertible of norm one with inverse of norm one. The disc variables
$v$ and $y$ are not inverted. Write $D_C$ for the circle version of $C$,
with the same monomials as $C$ and all weights one.

Elements are coefficient families tending to zero with the indicated
weights, off finite sets. The endpoint Gauss norms are multiplicative.
On finite sums this follows by breaking ties in a translation invariant
order on the exponent group, and the assertion extends by continuity.
The annulus norm is the maximum of its endpoint norms. In particular
all these rings are domains with complete power-multiplicative norms,
and their unit balls are their power-bounded subrings.

All four are perfectoid. For the circle and disc this follows by taking
$p$th roots of monomials and coefficients modulo $p$. For the annulus
the same proof works because a monomial's weight is the $p$th power
of its root's weight. Only finitely many terms survive modulo $p$,
and the coefficient field is algebraically closed. Their tilts are
the same weighted algebras over $k=K^\flat$, written with the same
variables. To see the identification, send each tilted monomial to
the sequence of its specified roots. The map is isometric on finite
sums by scaling the largest weighted coefficient to one and reducing
modulo a scalar of norm $|p|$ using the integral tilt comparison.
Here the reduction is coefficientwise, including on the annulus, since
division by a scalar just scales the norm. The same comparison shows
surjectivity modulo that scalar by finite sums. Successive approximation
and completeness give the identification. In particular the sharp of
a monomial of coefficient one is the corresponding monomial.

The map $B\to D$ is the inclusion. The other map will be
$C\to D_C\xrightarrow{\Phi}D$, where $\Phi$ is an isometric isomorphism
fixing $u$ and all its specified roots. We construct it on the tilt.

## 2. A triangular change of coordinates

For each $\ell\ge1$ set
$$
 s_\ell=\frac{p}{p-1}+\frac1\ell,\qquad
 \frac p{p-1}<s_\ell<\frac{p^2}{p-1}.
$$
Choose $\alpha_\ell\in k$ of norm $p^{-s_\ell}$.
Start with no torus variables. At stage $n+1$, for **each** unit-weight
monomial $z=u^a v^b w^e$ of $D$ in the preceding stages, and each
$\ell\ge1$, add one fresh pair $w_i,W_i$. This defines $I$ by taking
the union of the stages. Only monomials of coefficient one are indexed.
There are countably many, and every monomial of the final $D$ occurs
at some finite stage.

Define $\Phi^\flat:D_C^\flat\to D^\flat$ by
$$
 u\longmapsto u,\qquad y\longmapsto u^{-1}v,\qquad
 W_i\longmapsto w_i\big(1+\alpha_\ell z^p w_i^{-p}\big)
           =w_i+\alpha_\ell z^p w_i^{1-p}.                         \tag{1}
$$
Use the unique compatible roots in characteristic $p$. The image of
each torus variable and its inverse has norm one. The assignment is
invertible. After inverting the earlier stages, write $a$ for the
preimage of $\alpha_\ell z^p$. Recover the new coordinate by solving
$$
 x=W_i-a x^{1-p}.
$$
On the closed ball of radius $\|a\|<1$ about $W_i$ every element and
its inverse have norm one. Taking a negative integral power is
$1$-Lipschitz there by the difference of powers formula. This is a
contraction with a unique solution. In the other direction $w_i$ is
also the unique solution after applying (1). Taking all roots gives
contractive inverse homomorphisms. The inverses agree on earlier
stages and all their bounds are one, so they extend to the completions.

Untilting gives $\Phi$. It is isometric, since both maps are continuous
$K$-algebra homomorphisms between uniform algebras with spectral norms.
Equivalently the maps preserve the unit balls, and the scalar value group
is dense. We write $b|_D,c|_D$ for the two restrictions and put
$$
 d:B\oplus C\to D,\qquad d(b,c)=b|_D-c|_D .
$$

## 3. Why the tilted difference is not onto

Project $D^\flat$ onto its subalgebra with no $w$ variables by taking the
coefficient at multi-index zero. This is a contraction. It sends the
image of $B^\flat$ into the disc with nonnegative $u$-exponents. It sends
the image of $C^\flat$ into the image of the **original annulus** without
torus variables, under $y\mapsto u^{-1}v$.

For the second assertion take a monomial in the $C^\flat$ coordinates.
Remove the latest variables first. For a variable with exponent
$m/p^h$, $m\in\mathbf Z$, its image expands as
$$
 w_i^{m/p^h}
 \sum_{j\ge0}\binom mj
  (\alpha_\ell z^p)^{j/p^h} w_i^{-pj/p^h}.
$$
The expansion for negative $m$ converges since $|\alpha_\ell|<1$.
No earlier factor contains $w_i$. A constant coefficient requires
$m=pj$. For $m<0$ this is impossible. For $m>0$ the coefficient
$\binom{pj}{j}$ is divisible by $p$, since it equals
$p\binom{pj-1}{j-1}$. Only $m=0$ contributes. Thus the projection is
exactly the ordinary constant coefficient in the $W$ variables followed
by $y\mapsto u^{-1}v$. The identity extends from monomials by continuity.

Choose $\lambda\in k$ with $|\lambda|=R^{-1}$. The series
$$
 h=\sum_{m\ge2}\lambda^{\lfloor m/2\rfloor} u^{-1}v^m
$$
belongs to $D^\flat$ but is not a difference. Indeed after the projection
the disc contributes nothing at these exponents. The annulus would need
coefficients of absolute value $R^{-\lfloor m/2\rfloor}$ at
$u^{m-1}y^m$, whose weighted sizes $R^{m-1-\lfloor m/2\rfloor}$ are
unbounded. This is impossible. The image is nevertheless dense since
$C^\flat$ is dense in $D_C^\flat$ and (1) is an isomorphism.

## 4. Why the mixed-characteristic difference is onto

Fix $\ell$, abbreviate $\alpha=\alpha_\ell$, $s=s_\ell$, and put
$$
 c=p(\alpha^{1/p})^\sharp,\qquad |c|=p^{-1-s/p}.
$$
For every monomial $z$ choose the pair introduced for $(z,\ell)$. We claim
that in $D$
$$
 \left\|\Phi(W_i)-w_i-cz\right\|\le |c|p^{-\epsilon},              \tag{2}
$$
where $\epsilon>0$ depends only on $s,p$. Here $W_i,w_i,z$ on the
untilted side denote the sharps of the individual monomials.

Indeed, for $a=\alpha z^p w_i^{-p}$ in the tilt, the definition of sharp
gives
$$
 \Phi(W_i)=w_i(1+a)^\sharp
   =w_i\lim_{n\to\infty}\big(1+(a^{1/p^n})^\sharp\big)^{p^n}.
$$
For $1\le j\le p^n$ write $j/p^n=m/p^r$ in lowest terms.
The $j$th term of the binomial expansion has norm
$$
 p^{-(r+sm/p^r)}.
$$
In fact $v_p\binom{p^n}j=n-v_p(j)$, since
$\binom{p^n-1}{j-1}$ is a unit modulo $p$, as is seen by dividing
$1+X^{p^n}$ by $1+X$ in characteristic $p$.
Among nonconstant terms the unique largest occurs at $r=m=1$, i.e.
$j=p^{n-1}$ for $n\ge1$. To see this, $r+s/p^r$ decreases strictly
from $r=0$ to $1$ and increases strictly thereafter. For $r=1$ and
$m>1$ there is an extra cost at least $s/p$. One can take
$$
 \epsilon=\min\{1,\ s-1-s/p,\ 1+s/p^2-s/p,\ s/p\}>0.
$$
The exceptional coefficient satisfies
$$
 \binom{p^n}{p^{n-1}}/p
   =\binom{p^n-1}{p^{n-1}-1}\equiv1\pmod p
$$
by the same polynomial identity, including when $p=2$.
Furthermore $w_i(a^{1/p})^\sharp=(\alpha^{1/p})^\sharp z$.
This proves (2) by passage to the limit. In particular, the coefficient
which vanished in §3 now supplies the missing monomial.

The monomials form an orthonormal basis of $D$ in the sense of null
families. Choose the pair for each monomial once and define a continuous
$K$-linear map $S:D\to B\oplus C$ by
$$
 S(z)=(-w_i/c,-W_i/c).
$$
It has norm at most $|c|^{-1}$ and $\|1-dS\|\le p^{-\epsilon}<1$
by (2). Thus $S\sum_{j\ge0}(1-dS)^j$ is a bounded right inverse to
$d$ of norm at most $p^{1+s/p}$. The construction includes all $\ell$,
so the infimum of these bounds is $p^{p/(p-1)}$. No uniform contraction
factor as $\ell\to\infty$ is needed.

## 5. The global ring and its actual rational localisations

Let
$$
 A=B\times_D C=\ker d
$$
with the maximum norm. It is complete, uniform and power-multiplicatively
normed. The two restrictions are injective, so $A$ embeds in $B$ and
is a domain. It is Tate over $K$, and the element $u$ is global. We have
a strict exact sequence
$$
 0\longrightarrow A\longrightarrow B\oplus C
             \xrightarrow{d}D\longrightarrow0.                    \tag{3}
$$
We prove that its terms really are the sections of the proposed Laurent
cover. This is essential, since just taking a fibre product would not
justify this conclusion.

First,
$$
 B\langle U\rangle/(uU-1)=D,\qquad
 C\langle U\rangle/(U-u)=D_C\xrightarrow{\ \Phi\ }D.                \tag{4}
$$
For the first quotient a monomial of $D$ with $u$-exponent $a$ lifts
by replacing $u^a$ by $U^N u^{a+N}$ with $a+N\ge0$ and $N\ge0$ integral.
For the second use $U^N u^{a-N}$ with $a-N\le0$. Both lifts have norm
one, hence extend coefficientwise to null families. On finite polynomials
two such representatives differ by the displayed relation, by telescoping
one integer step at a time. This also shows that reduction followed by
the chosen lift fixes each polynomial modulo the relation. The images
of multiplication by the two relations are closed. In the first case
the Gauss norm is multiplicative and the factor has norm one. In the
second case use both endpoint Gauss norms, at each of which the factor
has norm at least one. Polynomial density now gives (4), with closed
algebraic ideals.

Adjoin $U$ throughout (3). The sequence stays exact by applying the
bounded right inverse coefficientwise. Use multiplication by $U-u$
as a vertical map from this sequence to itself. It is injective on
all terms, for instance by the endpoint bounds on the local terms and
the embedding on $A$. On $B,D$ the cokernels are $B,D$ by bounded
evaluation. On $C$ the cokernel is $D$ by (4). The induced map from
the latter to the overlap cokernel is the identity under this identification.
The snake lemma therefore gives
$$
 A\langle U\rangle/(U-u)\simeq\ker(B\oplus D\to D)\simeq B.
$$
The ideal is closed as the kernel of a continuous map into $B$, and
the isomorphism is topological by open mapping. The identical argument
with $uU-1$ uses (4) on $B$ and bounded evaluation at $u^{-1}$ on
$C,D$. It gives $A\langle U\rangle/(uU-1)\simeq C$. These are the
separated completed rational rings. The identifications respect all
restriction maps by construction, and (4) computes the intersection.

## 6. Stable uniformity on every rational domain

Here is a general argument for (3) with stably uniform local terms.
It avoids any flatness hypothesis on rational localisations.

Suppose $0\to E\to F_1\oplus F_2\to H\to0$ is a strict exact difference
sequence of Banach $K$-algebras, $E$ topologically identified with the
equaliser, and $F_1,F_2,H$ stably uniform. Consider the same single
graph equation on each term, of one of the forms
$$
 gU-q,\quad q\in K^\times,\qquad\text{or}\qquad U-b
$$
with $g,b$ global. On each local term multiplication is bounded below
in the spectral Gauss norm by $|q|$ or $1$, respectively. Indeed take
the supremum of the multiplicative Gauss norms over its bounded
multiplicative seminorms, using the spectral formula for uniform Banach
algebras. The zero ring causes no issue. The local quotients are
completed rational rings and remain stably uniform. The algebraic
ideals are closed by the lower bounds.

Adjoining a Tate variable preserves strict exactness by coefficientwise
bounded lifting, and the vertical multiplications are injective. The
snake lemma again identifies the global algebraic quotient with the
equaliser of the three local quotients, and gives surjectivity of
their difference. Closedness of the global ideal and the topological
identification follow as in §5. The new sequence is strict by open
mapping. The global quotient is uniform as a closed subalgebra with
the induced topology from a finite product of uniform algebras.

For an arbitrary rational datum $g,f_1,\ldots,f_m$ on $A$, express
a small nonzero scalar $q$ as
$q=c_0g+\sum c_i f_i$ with all $c_i$ power-bounded. This is possible
by scaling a unit-ideal relation. First adjoin $q/g$, so $g$ becomes
a unit, and then adjoin the $f_i/g$ one by one. This uses precisely
the two types of equations above. The auxiliary ratio is redundant
in the final ring since $q/g=c_0+\sum c_i(f_i/g)$. The universal
property therefore identifies the result with the requested completed
rational ring. Apply the argument starting with (3), whose three local
terms are perfectoid and hence stably uniform. This proves that $A$ is
stably uniform. The Buzzard–Verberkmoes theorem gives sheafiness.

## 7. The global ring is not perfectoid

Take $X=\operatorname{Spa}(A,A^\circ)$. Its two Laurent opens cover
all valuations, including higher ranks. Their algebras are $B,C$,
with intersection algebra $D$, by §5. They are nonzero perfectoid
algebras, and the adic charts use the integral subrings induced by the
rational localisations. In particular the intersection contains the
point from the Gauss norm on $D$.

If $A$ were perfectoid, Scholze's tilting theorem would identify this
entire rational diagram with a rational cover of the affinoid tilt,
with sections $B^\flat,C^\flat,D^\flat$ and **the very restriction
maps used in §3**. These identifications are functorial. In fact $u$
itself has a global system of compatible roots. Tate acyclicity on the
affinoid tilt makes the difference onto, contradicting §3. For an explicit alternative, the compatible roots give a global
parameter $u^\flat$ cutting out the two tilted opens. On an affinoid
tilt the overlap is the completed quotient obtained by adjoining
$u^\flat$ and its inverse as bounded variables. Every element lifts
to a restricted series in these variables. Group its monomials by
the sign of the difference of their exponents, cancelling paired
factors. This gives two convergent series on the respective sides,
hence a difference. Thus $A$ is not
perfectoid. In fact the tilt of the glued space cannot be affinoid
perfectoid either. If it were, these two tilted opens would be the
Laurent cover of that affinoid by the global tilted parameter and the
same contradiction would apply. There is consequently no conflict
with the known positive case of an affinoid perfectoid tilt.

## 8. The exact splitting constant

Write
$\rho=p^{-1}$, $\tau=\rho^{1/(p-1)}$, and set
$$
 L=\sup_{x\ne0}\inf_{d a=x}\frac{\|a\|}{\|x\|}.
$$
Section 4 gives $L\le\tau^{-p}$. Suppose $L<\tau^{-p}$, and choose
$\max(1,L)<M<\tau^{-p}$ and $\tau^p<\eta<1/M$.
On each of the three toric algebras an element of norm $\le H$ can be
approximated by a $p$th power with root of norm $\le H^{1/p}$ and
error $\le\eta H$. Indeed taking roots of all monomials with coefficients
gives an error at most $\rho H$ by the binomial formula. If the error
is $\le eH$, add the same type of root for this error. The new relative
error is at most $\rho e^{1/p}$ for $e\le1$. Iteration from one decreases
to $\tau^p$.

For $\|x\|=r>0$ split $x^p=d a$ with $\|a\|\le Mr^p$. Approximate $a$
by $b^p$ as above and put $z=d b$. Expanding the binomial about the
second term of the difference gives
$$
 \|z^p-x^p\|\le\max\{\eta M r^p,\rho M^{(p-1)/p}r^{p-1}\|z\|\}.
$$
Both constants are less than one. Power-multiplicativity forces
$\|z\|\le r$, and expanding again gives
$\|x-z\|\le\max(\eta M,\rho M^{(p-1)/p})^{1/p}r$.
Iteration on the remaining error gives an exact split at cost $M^{1/p}$.
Letting $M$ decrease gives $L\le1$.

Finally for any $a\in A^\circ$ choose local roots to error $\eta'$ with
$\tau^p<\eta'<\rho$. The norm $s$ of their difference satisfies
$s^p\le\max(\eta',\rho s)$, hence $s\le(\eta')^{1/p}<\rho^{1/p}$.
Subtract an exact lift of the difference of norm less than $\rho^{1/p}$,
using $L\le1$. The corrected roots glue by (3). Their $p$th power
differs from $a$ by norm less than $\rho$, by the binomial formula.
Thus Frobenius on $A^\circ/p$ is surjective, contradicting the theorem.
It follows that $L=p^{p/(p-1)}$.

The construction gives the negative answer with sheafiness and stable
uniformity in mixed characteristic. In characteristic $p$ the unique
local roots glue on any sheafy presentation, giving the opposite answer.
