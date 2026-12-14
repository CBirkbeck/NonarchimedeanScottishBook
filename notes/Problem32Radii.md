# Problem 32 for arbitrary polyradii

**Theorem.** Let $K$ be a perfectoid field, $A$ a complete perfectoid Tate
$K$-algebra and $B$ a Banach quotient of
$K\langle r_1^{-1}X_1,\ldots,r_n^{-1}X_n\rangle$ for **any** positive real
numbers $r_i$. Then $R=A\widehat\otimes_K B$ is sheafy for every ring of
integral elements. In particular the result includes non-strict, singular
and nonreduced affinoids.

We use the [strict theorem](../LocalPerfectoid/Questions/Q32/IndMain32.lean)
over a new perfectoid field. [Polyradius.lean](../LocalPerfectoid/Questions/Q32/Polyradius.lean) proves this directly when all radii have a positive power in the value group. Its theorem `problem32_split_descent` handles an arbitrary complete Hausdorff Tate ring once it maps into a strict tensor product over a possibly different perfectoid field with a continuous module retraction. This dispenses with the comparison of all rational section rings in §4. The [graded descent theorem](../LocalPerfectoid/Questions/Q32/WeightedDescent.lean) derives the two perfectoidness assertions and the continuous splitting from the series data below. [AnyRadius.lean](../LocalPerfectoid/Questions/Q32/AnyRadius.lean) proves the theorem above for a **continuous surjective** presentation. It also covers the zero ring.

### The construction checked in Lean

* [Radii](../LocalPerfectoid/Questions/Q32/Radii.lean) takes a complement of the rational span of the logarithmic value group in the whole real line. One choice works simultaneously for every radius. [Laurent](../LocalPerfectoid/Questions/Q32/Laurent.lean) and [Series](../LocalPerfectoid/Questions/Q32/Series.lean) put the weighted Gauss norm on the group algebra and prove convergence of its coefficient expansion after completion. [Overfield](../LocalPerfectoid/Questions/Q32/Overfield.lean) proves invertibility and norm multiplicativity using a dominant monomial.
* [ScalarExtension](../LocalPerfectoid/Questions/Q32/ScalarExtension.lean) proves perfectoidness upstairs and extends bounded maps coefficientwise. The scalar action estimate works also for a quotient norm in which the norm of one is not specified. [Strict](../LocalPerfectoid/Questions/Q32/Strict.lean) constructs a surjection by summing lifts of individual terms. The open mapping theorem supplies the uniform lifting bound on the original quotient.
* [Gauge](../LocalPerfectoid/Questions/Q32/Gauge.lean) chooses compatible gauges using a small scalar in the base field. The spectral norm on the perfectoid algebra preserves its given uniformity. The gauge on the completed tensor makes both coprojections bounded.
* [TensorRetraction](../LocalPerfectoid/Questions/Q32/TensorRetraction.lean) shortens §3. The tensor universal property gives maps from the original tensor to the strict tensor and from there to the weighted series on the original tensor. They compose to the constant inclusion by checking the two coprojections. Taking the zeroth coefficient gives a continuous linear retraction. This proves exactly what split descent needs, without requiring a tensor associativity isomorphism.

### Scope of the graded theorem

* [Monomials.lean](../LocalPerfectoid/Questions/Q32/Monomials.lean) specifies the multiplication of monomials, the norm of one monomial with coefficient, contractive projections to each degree, and existence of convergent expansions. The [leading term proof](../LocalPerfectoid/Questions/Q32/Leading.lean) works over any linearly ordered cancellative additive monoid. It gives the coefficient bounds and proves power-multiplicativity on all sums, including the case of several terms of maximal norm.
* [Weighted.lean](../LocalPerfectoid/Questions/Q32/Weighted.lean) proves the perfectoid assertion in §2. Its rescaling lemma works for an arbitrary positive real weight. If $r>0$ and $|\delta|<1$, choose $b$ with $1<|b|$ and $|\delta||b|\le1$, choose $n$ with $|b|^n\le r<|b|^{n+1}$, then choose $c$ with $|c|^p=|b|^{n+1}$. Thus $r\le |c|^p$ and $|\delta||c|^p\le r$. Take $r=\|a_q\|$ for a nonzero coefficient and $\delta=p/\pi^p$.
* [ConstantTerm.lean](../LocalPerfectoid/Questions/Q32/ConstantTerm.lean) constructs the retraction on the strict tensor presentation. It assumes a continuous homomorphism into that ring, a family of monomials with zeroth term one, existence of expansions and a neighbourhood bound for the constant term on **finite** sums. Passing to the limit gives continuity and forces the constant term of any expansion of zero to vanish. Additivity and linearity follow from adding and scaling expansions. The argument requires no norm on the completed tensor ring.
* In `problem32_graded` the exponents are $p$-divisible. The proof uses these three results and applies descent on all rational charts. The strict coefficient algebra upstairs and the series presentations are inputs. In particular the theorem does not assert their existence for an arbitrary original quotient.

## 1. A field with a coefficient projection

Use additive logarithms and put $\Gamma=\mathbf Q\log|K^\times|$ (the
rational span). Choose $s_1,\ldots,s_m>0$ whose logarithms modulo $\Gamma$
form a basis for the span of the classes of the $\log r_i$. Put
$G=\mathbf Q^m$, $w(q)=\prod s_j^{q_j}$ and form
$$
 L=\left\{\sum_{q\in G}a_q Z^q:\ a_q\in K,\quad |a_q|w(q)\longrightarrow0\right\}.
$$
Here and below convergence of a family means off finite sets. Use the weighted
supremum norm and convolution, equivalently complete the normed group algebra.
Every nonzero series has a unique largest term by independence. Removing that
monomial leaves a unit of the form $1+h$ with $\|h\|<1$. This proves that
$L$ is a field with multiplicative norm. For each $i$ some positive integral
power $r_i^{d_i}$ belongs to $|L^\times|$. We do **not** need $r_i$ itself
to be in the value group.

For any Banach $K$-space $M$ extension to $L$ is the weighted null family space
$$
 M_L=M\widehat\otimes_K L
      \simeq \{(a_q)_{q\in G}:\|a_q\|w(q)\to0\}.
$$
Indeed a finite sum of monomials has projective tensor norm at most the
displayed maximum, and the coefficient functionals on $L$ of norm $w(q)^{-1}$
give the reverse inequality. These sums are dense. In particular the functor
preserves strict exact sequences by lifting coefficients with a uniform
bound. It also has a natural bounded $K$-linear retraction $P_M:M_L\to M$
onto coefficient zero. Multiplicativity of the retraction is unnecessary.

## 2. Perfectoidness upstairs

Apply the preceding formula to $M=A$ with its spectral norm, a complete
power-multiplicative $K$-algebra norm by uniformity. The zero ring is harmless.
The weighted norm on $A_L$ is power-multiplicative. For a nonzero series choose
the greatest index among the finitely many maximal terms in a translation
invariant order on $G$. In its $k$th power the coefficient at $k$ times this
index has one contribution of full weight, the $k$th power of the chosen
coefficient. Every other contribution has strictly smaller weight, uniformly
so by the null family condition. This also handles ties caused by norms in
$A$. Hence the unit ball is exactly $A_L^\circ$.

In characteristic $p$, take roots coefficientwise and divide indices by $p$.
In mixed characteristic choose $\pi\in K$ with $|p|<|\pi|^p<1$. We use
surjectivity of Frobenius on $A^\circ/p$, the usual perfectoid algebra
criterion over $K$ (see [Kedlaya–Liu, §3.6](https://arxiv.org/abs/1301.0792)).
For a term $a_qZ^q$ of weight at most one choose $c\in K^\times$ with
$$
 \|a_q\|\le |c|^p,\qquad |p|\,|c|^p w(q)<|\pi|^p .
$$
Such a choice is possible by density of the value group. Lift
$a_q/c^p$ modulo $p$ to a $p$th power $b^p$ with $b\in A^\circ$. Then
$c b Z^{q/p}$ has $p$th power differing from the given term by weight
less than $|\pi|^p$, and has weight at most one **by power-multiplicativity**.
Sum these roots for the finitely many terms of weight greater than
$|\pi|^p$. All cross terms vanish modulo $\pi^p$ since $p\in\pi^p K^\circ$.
This proves the perfectoid criterion with parameter $\pi$. Taking $A=K$
also proves that $L$ is a perfectoid field.

## 3. Strictification

Extension of the original Tate algebra gives the same weighted Tate algebra
over $L$, by reordering the two null families. Strict exactness gives a
Banach quotient onto $B_L$. Choose $c_i\in L^\times$ of norm $r_i^{d_i}$.
The algebra upstairs is finite free over the unit Tate algebra in
$U_i=X_i^{d_i}/c_i$, with basis $X^e$ for $0\le e_i<d_i$. Grouping
monomials by their residue classes proves the assertion for restricted
series, with each summand's Gauss norm multiplied by $r^e$.
Adjoining finitely many generators $X_i/b_i$ with $|b_i|\ge r_i$ gives
an actual surjection from a unit Tate algebra. Thus $B_L$ is strict.
Associativity and the scalar extension identity for completed projective
tensor products give
$$
 R_L\simeq A_L\widehat\otimes_L B_L.
$$
The maps in this identity are induced on dense tensors by multiplying
the two scalar factors and, conversely, placing the scalar on the first
factor. Both are bounded. The strict theorem gives sheafiness of $R_L$.

## 4. Descent on every rational chart

The formal proof in [SplitDescent.lean](../LocalPerfectoid/Questions/Q32/SplitDescent.lean) uses a shorter route. On each rational chart the module retraction localises by clearing the common denominator. Multiplying by one fixed power of a pseudouniformiser takes the projected ring of definition inside the original ring of definition. This gives continuity and extends the retraction to the completions. The composite from a downstairs chart into the pair of upstairs Laurent pieces is therefore a topological embedding. It factors continuously through the downstairs pair, so that restriction is an embedding too. Its image is closed by completeness. Iteration and the Laurent gluing theorem give sheafiness. Here is the alternative direct comparison.

Fix $R^+$ and give $R_L$ the full power-bounded plus ring. Restriction of
valuations lands in $\operatorname{Spa}(R,R^+)$ since $R^+$ maps to
power-bounded elements. The inverse image of each rational domain $V$ is
given by the same rational datum. Its ring is canonically
$$
 \mathcal O_{R_L}(V_L)=\mathcal O_R(V)\widehat\otimes_K L.
$$
Indeed present the rational ring by adjoining unit Tate variables for
$f_i/g$ and taking the separated quotient by $(gT_i-f_i)_i$. Extension
commutes with the Tate variables by the null family formula. It commutes
with the quotient by the **closure** of the ideal by strict exactness,
and the extended closed subspace is the closure of the new ideal by
polynomial approximation in the scalar factor. The isomorphisms are
natural under restrictions by uniqueness on the dense localisations.
This works equally for iterated charts and empty domains.

Take a finite rational cover of any rational $V$. It pulls back to a
cover of $V_L$. In the augmented Čech diagram the maps $P_M$ on sections
commute with every restriction. Thus the original diagram is a retract,
as a diagram of Banach spaces, of the base changed one. Injectivity and
gluing descend immediately. Explicitly extend a matching family, glue it
upstairs, and take coefficient zero. This is a continuous gluing operator
on compatible tuples whenever the upstairs one is continuous. Rational
domains are a quasi-compact basis, so these checks suffice. No surjectivity
of the map on adic spectra or flatness of a rational localisation was used.
