# Problem 30. A one-dimensional domain with a nonnoetherian analytic stalk

**Negative answer in every prime characteristic.** The [unconditional Lean theorem](../LocalPerfectoid/Questions/Q30/Solution.lean) constructs a complete strongly noetherian Tate domain of Krull dimension one with a nonnoetherian analytic stalk at a rank-one point of support zero. The [stalk computation](../LocalPerfectoid/Questions/Q30/Structure.lean) proves all three local assertions below.

**Verified refinement.** For every prime $p$
there is a complete strongly noetherian Tate **domain** $A$ of Krull dimension
one and a rank-one point $x$ of $\operatorname{Spa}(A,A^\circ)$ with support
zero such that, for $S=\mathcal O_{X,x}$ and its maximal ideal $\mathfrak m$,

* $S$ has dimension zero and $z^p=0$ for every $z\in\mathfrak m$,
* $\mathfrak m$ is not nilpotent,
* $\dim_{\kappa(x)}\mathfrak m/\mathfrak m^2=\aleph_0$, where $\kappa(x)=S/\mathfrak m$.

In particular $S$ is not noetherian. The global norm is nonuniform. This
example does not answer the question with a uniformity assumption.

This proof develops the [ordinary exponent construction](review/Problem30Ordinary.md)
and the [patching method](review/Problem30.md). We identify actual completed
rational neighbourhoods and compute the stalk directly. Section 7 also
supplies every witness for the existing [Lean criterion](../LocalPerfectoid/Questions/Q30/ThirtyDual.lean).
[Strong.lean](../LocalPerfectoid/Questions/Q30/Strong.lean) proves strong noetherianity on the same concrete graph used in the derivation argument. [Section 8](#8-verification-and-patching-details) records the exact scope of the verification.

## 1. The radii and the derivations

Take $a=1$, $b=2+\sum_{j\ge1}4^{-j!}$ and write the truncation through $j=i$
as $r_i=h_i/L_i$ with $L_i=4^{i!}$. Then $a<r_1<r_2<\cdots\to b$,
$b$ is irrational by the unbounded gaps in its base-four digits, and
$\sum_i(bL_i-h_i)<\infty$ since the scaled tails are at most
$2\cdot4^{-i\cdot i!}$. Choose irrational $s_i\in(r_i,r_{i+1})$.

Let $k$ be rational over $\mathbf F_p$ on disjoint sets of variables indexed
by $i\ge1$, and put $K=k((\pi))$, $|\pi|=e^{-1}$. We specify the variables
and commuting derivations $D_i$ on $k[\pi^{\pm1},T^{\pm1},Y_1,\ldots,Y_n]$.
They kill $\pi,T,Y$ and all variables with other indices. Write
$|\pi^d T^m|_s=e^{-d+sm}$ and give $Y$ unit weight.

Start at index $i$ with $u_{i,n}$ for $n\ge0$ and
$$D_i u_{i,n}=\pi^{\lceil s_i n\rceil}T^n.$$
In particular $D_i u_{i,0}=1$. At each of countably many stages, for each
monomial $f$ in the variables so far at this index and each pair of integers
$h,L$ with $L>0$, add a fresh variable $w$ with
$$
 D_iw=
 \begin{cases}
   \pi^h T^L D_i f & h/L>s_i,\\
   \pi^{-h} T^{-L}(D_i f)_{\ge L} & h/L<s_i .
 \end{cases}
$$
The truncation keeps degrees in $T$ at least $L$. These assignments involve
only earlier symbols. Each derivative of a variable has nonnegative $T$-degrees
and norm at most one at $s_i$, by induction. The Leibniz and quotient rules
give the same assertions on $k$, since nonzero constants in $k$ have norm
one. Distinct $D_i$ commute by disjointness. No condition on $D_i^2$ is used.

## 2. Banach rings with derivative constraints

For a compact interval $I=[l,r]\subseteq[a,b]$ let $R_I(n)$ consist of
restricted Laurent series $\sum c_{m,\nu}T^mY^\nu$ over $K$ with
$m\in\mathbf Z$, $\nu\in\mathbf N^n$ and
$|c_{m,\nu}|\max(e^{lm},e^{rm})\to0$ off finite sets. The norm is the
maximum of the endpoint Gauss norms. At each $s\in I$ the Gauss norm is
multiplicative, by breaking ties by a monomial order on finite sums and
passing to limits. Restrictions are injective by uniqueness of coefficients.
Write a singleton as a subscript $s$. For $r\le s_i$, $D_i$ extends
contractively by density. On a common such interval all products $D_J$ of
distinct contractive derivatives form a null family on each input, first on
polynomials over $k[\pi^{\pm1}]$ and then by approximation.

Inside the Banach algebra of restricted sums
$\sum_J g_J\epsilon_J$ over $R_I(n)$ use the supremum norm, $J$ ranging over
finite subsets of positive integers, with commuting $\epsilon_i^2=0$ and
$\epsilon_J=\prod_{i\in J}\epsilon_i$. Define $A_I(n)$ by the closed equations
$$
      g_{J\cup\{i\}}=D_i g_J\quad\text{on } I\cap(-\infty,s_i],
      \qquad i\notin J,
$$
omitting empty intervals. Leibniz proves closure under products. For any $g$
we have $g^p=g_\varnothing^p$ by continuity from finite sums. All these
algebras are Banach over $F=\mathbf F_p((\pi))$. We use this **smaller**
field for open mapping, since constants from $k$ can have nonzero derivatives.
Regrouping null families gives $A_I(n)=A_I(0)\langle Y_1,\ldots,Y_n\rangle$.

An index $i$ with $s_i<l$ is free. When $l<b$ there are finitely many of
these. The ring is the finite free extension of its subring omitting the
free coordinates by adjoining those square-zero variables. In that subring
the empty component is injective by induction on $|J|$ and injectivity of
restriction to any nonempty interval. In particular $A=A_{[a,b]}(0)$ is a
domain. It is complete and Tate, with unit ball as ring of definition and
topologically nilpotent unit $\pi$. Away from all $s_i$ and $b$, on any
interval avoiding them, the ring is just $R_I(n)$ with the finitely many
free square-zero variables adjoined. Indeed all other components are the
contractive mixed derivatives of these free components. This identification
is isometric, also at a rational singleton.

For finite polynomials over $k[\pi^{\pm1}]$ the **graph lift**
$H\mapsto\sum_J D_JH\,\epsilon_J$ is defined on every interval. It is a
finite sum and multiplicative, by commutation and the iterated Leibniz rule.

## 3. Exactness at rational cuts

For $l<t<r$, $t$ rational, we prove strict exactness of
$$
 0\longrightarrow A_{[l,r]}(n)\longrightarrow
 A_{[l,t]}(n)\oplus A_{[t,r]}(n)
 \xrightarrow{\mathrm{difference}} A_t(n)\longrightarrow 0. \tag{1}
$$
Matching is coefficientwise. Both restrictions have dense image. For
$i\in P=\{i:s_i<t\}$ the graph lift of
$u_{i,n}\pi^{-\lceil s_i n\rceil} T^{-n}$ tends to $\epsilon_i$ at $t$.
Thus the closure contains all free variables. For a polynomial $H$ its
graph lift has free components $D_JH$ for $J\subset P$. Multiplying such
lifts by $\epsilon_J$ and working downwards in $|J|$ isolates every
polynomial in every free component.

Here is the uniform estimate for surjectivity. For $i\in P$ choose
$s_i<h'_i/L'_i<t$. For $i\notin P$ keep $h_i,L_i$ above except for finitely
many changes to ensure $t<h_i/L_i<s_i$. With positive denominators we have
$$
 \gamma=\inf\big(\{tL'_i-h'_i:i\in P\}\cup
                  \{h_i-tL_i:i\notin P\}\big)>0,\qquad
 C=\sum_{i\in P}(h'_i-aL'_i)+\sum_{i\notin P}(bL_i-h_i)<\infty.
$$
For the first assertion use $h_i/L_i\to b>t$. The second is the scaled tail
estimate of §1.

Prescribe a free component $J\subseteq P$. Expand its coefficients in $\pi$.
The basic terms are
$$
 H=\pi^d c^p T^mY^\nu\prod_{i\in E}f_i ,
$$
where $E$ is finite, $0\ne c\in k$ and each $f_i$ is a single monomial in
variables at $i$. Indeed write a rational function $u/v$ as
$uv^{p-1}/v^p$ and expand the numerator, grouping by index. No term costs
more than the original coefficient. This grouping is essential for a bound
independent of degrees.

* For $m\ge0$, on the left replace $f_i$ for $i\in E\cap P$ by
  $f_i-\pi^{-h'_i}T^{-L'_i}w$, using the first assignment of §1. Its
  derivative vanishes. The correction costs at most $e^{-\gamma}$ at $t$
  and $e^{h'_i-aL'_i}$ on the left. All remaining derivatives are
  contractive there. Take the full graph lift of the modified term and
  multiply by $\prod_{i\in J}(u_{i,0}+\epsilon_i)$. The norm is at most
  $e^C|H|_t$. At $t$ the $J$-component is the modified term and additional
  free components occur only at proper subsets of $J$.
* For $m<0$, on the right replace $f_i$ for $i\in E\setminus P$ by
  $f_i-\pi^{h_i}T^{L_i}w$, using the second assignment. Its derivative is
  $(D_i f_i)_{<L_i}$, bounded by $e^{(b-s_i)L_i}\le e^{bL_i-h_i}$ on the
  right. The correction costs at most $e^{-\gamma}$ at $t$ and
  $e^{bL_i-h_i}$ on the right. Take the graph lift using only indices
  outside $P$, multiply by $\epsilon_J$, and negate for the difference
  map. Indices in $P$ are free throughout the right interval. The same
  bound $e^C|H|_t$ holds and only the desired free component occurs at $t$.

The residual in component $J$ expands into finitely many terms of the same
kind of norm at most $e^{-\gamma}|H|_t$. Repeat according to the current
sign of $m$. At depth $j$ the bound decays by $e^{-j\gamma}$, so the lifts
converge with the original uniform bound. Sum over the null family and
correct the smaller components in descending order of cardinality. This
proves (1). Strictness also follows from open mapping over $F$.

## 4. Quotients and patching

For $g$ with nonzero empty component multiplication by $g$ is a closed
embedding on every subinterval. Multiplication by $g^p$ acts componentwise
and is bounded below by the smaller of the two positive endpoint norms of
$g_\varnothing^p$. Boundedness of multiplication by $g^{p-1}$ gives the
claim. Hence $C_I=A_I(n)/(g)$ is Banach, and (1) stays exact modulo $g$
by the snake lemma, with dense restrictions to the overlap.

For either side $J$ of a cut $t=h/L$, use $u=\pi^{-h}T^{-L}$ on the left
and $u=\pi^hT^L$ on the right. Its norm is one at $t$ and greater than one
at the other endpoint. Then
$$
 A_J(n)\langle U\rangle/(U-u)\simeq A_t(n). \tag{2}
$$
Multiplication by $U-u$ is bounded below by one on each component by the
endpoint Gauss norms, so the quotient is complete. Polynomials reduce to
constants. The quotient norm of a constant $z$ is at least $\|z\|_t$ by
evaluation and at most $\|u^{-N}z\|_J$ by the representative
$U^Nu^{-N}z$. The latter tends to $\|z\|_t$. Density proves (2), and
coefficientwise lifting gives $C_t=C_J\langle U\rangle/(U-u)$.

If $C_J$ is noetherian, its map to $C_t$ is flat. Here are the details.
Submodules of finite free modules over a noetherian Banach $F$-algebra $C$
are closed. Choose finite generators for the closure, and approximate them
by elements of the submodule. The original surjection from a finite free
module has bounded lifts by open mapping. Perturbing its generators by less
than half the inverse lifting bound leaves it surjective, by geometric
iteration. Thus the closure is contained in the submodule. Finite modules
accordingly have quotient Banach topologies with all maps strict, by
presentations and open mapping. Taking null sequences is exact on them and
equals tensoring with $C\langle U\rangle$ by finite presentation. This gives
flatness of the series algebra. Multiplication by $U-u$ on such sequences
is injective by the coefficient recurrence since $u$ is a unit. The resulting
two-term flat resolution proves vanishing of first Tor with every finite
module, hence the asserted flatness.

Suppose both side quotients are noetherian. The overlap $C_t$ is noetherian
by the rational singleton description in §5 below. For any finite tuple
in the fibre product, the two modules of relations map densely into the
overlap relation module by flatness and density of the coefficient maps.
Their difference is onto. Indeed choose generators of the overlap relation
module, which is a closed kernel in a finite free module. Open mapping
gives bounded lifts to coefficients in these generators. Split the
coefficients into differences with a uniform bound by (1) modulo $g$.
Approximating each generator by relations from both sides now yields the
desired difference to within half the original norm, provided the generator
errors are smaller than half the inverse product of the two lifting bounds.
Iterating proves surjectivity.

For any ideal in the fibre product choose a finite tuple from it generating
both extended ideals. For each element of the ideal the two coefficient
vectors expressing it differ on the overlap by a relation. Subtract the
just-constructed lifts of this relation from the vectors. They now glue.
This proves noetherianity of the quotient on the union.

## 5. Strong noetherianity and dimension

When the endpoints $l=h/L,r=j/L$ are rational, $R_I(n)$ is finite over
the image of $K\langle Y,U,V\rangle$ with $U=\pi^jT^L$ and
$V=\pi^{-h}T^{-L}$. Group exponents by residue modulo $L$ and separate
positive and negative multiples of $L$. The remaining bounded powers of
$T$ change weights by a bounded factor, so the resulting series are
restricted. This proves noetherianity by the Tate algebra theorem, also
at a rational singleton. For $n=0$ the dimension is at most one since
$UV=\pi^{j-h}$, using the ordinary dimension theorem for the two-variable
Tate algebra.

Induct on $n$ for nondegenerate intervals with rational left endpoint and
right endpoint rational or $b$. It suffices to show $A_I(n)/(g)$ noetherian
for each $g$ with nonzero empty component. Indeed remove the finitely many
free variables. The remaining ring injects into $R_I(n)$, and each of its
nonzero principal quotients is a quotient of the corresponding $A_I(n)/(g)$
by killing the free variables. Choosing a nonzero member of any nonzero
ideal now proves finite generation. Restore the free variables by a finite
extension.

Away from the thresholds and $b$ use small rational intervals and the
ordinary description of §2. At $s=s_i$ or $b$, irrationality gives just one
pair of exponents of $\pi,T$ among the leading terms of $g^p$. Divide by
that monomial. On a sufficiently small closed neighbourhood the result is
a nonzero polynomial $P(Y)$ over $k^p$ plus an error of norm strictly below
one. Indeed only finitely many terms can compete by the null family
condition on $I$. The estimate holds in the constrained norm itself since
$g^p$ and this polynomial have only empty components.

For $n=0$ the result is a unit. For $n>0$ use the isometric substitution
$Y_j\mapsto Y_j+Y_n^{m_j}$ for $j<n$ with powers large enough to separate
the weighted degrees of the finitely many monomials. The leading coefficient
in $Y_n$ is now a nonzero element of $k^p$. Divide by it. Division by the
monic polynomial part is contractive on polynomials, extends to restricted
series, and geometric iteration corrects the strictly smaller error. Thus
the quotient by $g^p$ is finite over $A_J(n-1)$ on each sufficiently small
interval $J$. The same holds modulo $g$. Take a finite subdivision with
rational interior cuts subordinate to these neighbourhoods and patch by §4.
This proves the induction.

In fact for $n=0$ every nonzero principal quotient of $A$ is Artinian.
In the preceding subdivision choose the interior cuts to avoid ties for
the dominant exponent of $g_\varnothing$. Only finitely many ties occur
since only finitely many Laurent terms can dominate on the compact interval.
At those cuts $g$ is a unit, by the same monomial argument applied to
$g^p$. Thus (1) modulo $g$ identifies the quotient with the finite product
of the local quotients. They are zero near the irrational thresholds and
$b$. Elsewhere the ordinary annulus is a domain of dimension at most one
and $g_\varnothing\ne0$, so its quotient by $g_\varnothing^p$ is Artinian,
as is any finite algebra over it. Finally $1-\pi T$ is nonzero and vanishes
under empty-component evaluation at $T=\pi^{-1}$ at the left endpoint.
Thus $A$ is not a field and has dimension exactly one.

## 6. The actual stalk

Take $x$ given by the empty component at $b$. The Gauss ring $R_b(0)$ is a
complete field by the unique largest monomial and geometric inversion.
The evaluation $\rho:A\to R_b(0)$ is continuous and injective, and sends
power-bounded elements into the unit ball.

For rational $t=h/L\in(a,b)$ put $u=\pi^{-h}T^{-L}$. The rational
neighbourhood $|u|\le1$ has ring **exactly** $A_{[t,b]}(0)$. To see this,
adjoin the Tate variable $U$ throughout (1), and take the cokernels of
multiplication by $U-u$. The multipliers are injective by the coefficient
recurrence. On the left the cokernel is $A_t(0)$ by (2), on the right it
is $A_{[t,b]}(0)$ by bounded evaluation, and on the overlap it is $A_t(0)$
again. The left-to-overlap map is the identity in these descriptions.
The snake lemma therefore identifies the global algebraic quotient with
the right ring by restriction. Its defining ideal is closed as a kernel
and open mapping identifies the topologies. This is the separated completed
rational localisation. The identifications commute with restriction by
density.

These neighbourhoods are cofinal. For any datum containing $x$, a nonzero
denominator $g$ has a unique dominant Laurent term in its empty component at
$b$, hence on some $[t,b]$. Inverting $g^p$ by a geometric series there
inverts $g$. For each nonzero numerator $f$ with $|\rho(f)|\le|\rho(g)|$
the inequality persists near $b$. In case of equality the dominant terms
have the same $\pi,T$ exponents by irrationality. Hence $(f/g)^p$ has norm
at most one there, so $f/g$ is power-bounded. In the canonical plus ring
of the rational neighbourhood one must also check the higher-rank points.
For this, the leading coefficient of $(f/g)^p$ in the equality case is in
$k^p$ and is already a global power-bounded constant. The remaining terms
have norm strictly less than one after shrinking. In the strict case the
whole ratio to the $p$th power has norm less than one. Topologically
nilpotent elements belong to every open integrally closed plus ring,
and integral closedness gives the desired bounds on the ratios.

Huber's sheaf theorem applies by §5. Consequently
$$
 S=\varinjlim_{t\uparrow b} A_{[t,b]}(0)
$$
with injective transition maps, all inside the restricted algebra of
$\epsilon$'s over $R_b(0)$. An element of nonzero empty component becomes
a unit by the preceding argument. At each stage the kernel of the empty
component is the ideal of the finitely many free variables, by §2. Hence
$\mathfrak m=(\epsilon_1,\epsilon_2,\ldots)$ in the stalk and every member
has $p$th power zero. Every product of distinct variables survives by
evaluation at $b$. Moreover every product of two elements of $\mathfrak m$
has zero singleton coefficients. Taking singleton coefficients therefore
proves linear independence of the displayed generators modulo
$\mathfrak m^2$ over the residue field. This gives all claims, including
the strictly increasing chain $(\epsilon_1,\ldots,\epsilon_n)$.

## 7. Explicit derivations for the Lean statement

Reindex positive integers from zero. Let $d_i$ be singleton coefficient
$i$ at $b$ in the same field as $\rho$. It is continuous by the norm and
satisfies the derivation rule by convolution. Choose $s_i<h/L<b$, $L>0$,
and write $a_n=\lceil s_i nL\rceil$. Set
$$
 U_i=\pi^{-h}T^{-L},\quad
 z_i(n)=u_{i,nL}\pi^{-a_n}T^{-nL}+\epsilon_i,\quad
 H_i(n)=\pi^{hn}\big(u_{i,(n+1)L}\pi^{-a_{n+1}}T^{-L}
                         -u_{i,nL}\pi^{-a_n}\big).
$$
The middle expression is a graph lift, and the derivatives in the last
cancel, so all three belong to $A$. Directly,
$$
 d_jz_i(n)=\delta_{ij},\qquad z_i(n+1)-z_i(n)=H_i(n)U_i^n,\qquad
 \|H_i(n)\|\le e^{1+(s_i-a)L-(h-s_iL)n}.
$$
Also $|\rho(U_i)|<1$ and $|\rho(z_i(n))|\le e^{1-(b-s_i)nL}\to0$.
These verify the hypotheses of
[nonnoetherian_stalk_of_derivations](../LocalPerfectoid/Questions/Q30/ThirtyDual.lean)
without assuming existence of unspecified maps.

Finally the graph lifts of $u_{i,n}$ have $p$th powers of norm one and
norm at least $e^{(b-s_i)n-1}$. Thus $A^\circ$ is unbounded. This explains
why the topology cannot be replaced by the supremum norm in this example.

## 8. Verification and patching details

The Lean modules below are in [Q30](../LocalPerfectoid/Questions/Q30/README.md).
All use the same two integral exponents $(d,m)$ for $\pi^dT^m$.

* `Radii` proves irrationality, summability and the simultaneous choice of shifts.
  `Annulus`, `Restriction`, `GaussField` and `Cut` construct the ordinary ring
  as a completion over the trivially valued residue field. Expanding each
  Laurent coefficient in $\pi$ gives precisely this completion. For each
  fixed $m$ the nonzero $d$ are bounded below, and above any positive norm
  threshold only finitely many pairs survive. Conversely, the same finiteness
  follows by first discarding small $T$-coefficients, then truncating each
  remaining $\pi$-series. A maximizing coefficient of an approximant within
  $\|x\|$ of $x\ne0$ persists in all closer approximants. This proves
  injectivity of every restriction, even to a single radius.
* `Correction` uses finite words, so two orderings of one monomial can give
  separate auxiliary letters. It also allows redundant zero shifts. The
  estimate uses only strictly positive denominators. Each derivative is a
  finite list of terms carrying the bound at its threshold, with no
  cancellation required. `Expansion` proves the grouped expansion and the
  mixed product rule. The logarithmic cost is paid once per index, even
  for a word of arbitrarily high degree. `uniform_term` bounds the error on
  the overlap and every mixed component at each endpoint of the chosen side.
* `Rational`, `Symbols` and `Derivative` differentiate the residue field
  first. A nonzero residue-field denominator maps to a unit whose inverse
  has norm one, even for a target which is only a commutative ring.
  In `Example`, choose $H,N$ with $s_iN+1<H<bN$. With $U_i=\pi^{-H}T^{-N}$
  rescale $u_{i,nN}$ by $\pi^{(H-1)n-\lceil s_i nN\rceil}$. The exponent
  is nonnegative and the derivative is exactly $(\pi U_i)^{-n}$.
  This yields `Graph.Inputs` directly and avoids a change of transcendence
  basis in `Ordinary`. No approximation by full graph lifts is assumed.
  `Point` proves zero support and the associated-sheaf assertion.
* `Principal` proves the Frobenius identity by using the projection onto
  terms containing a fixed index as a derivation of the convolution algebra.
  It proves multiplicativity of the singleton norm, the closed embedding
  for multiplication and the finite decomposition over the graph with free
  variables omitted. `Glue` and `Local` prove isometric gluing for the
  constrained rings without extra Tate variables. A face may be tested at
  the left endpoint. On the contractive part the two sides of the equation
  belong to an ordinary annulus, and equality at one radius detects equality
  throughout. In particular `global_piece` identifies this construction with
  the graph used for the stalk.

Three points in the noetherianity argument merit care.

1. A free coefficient of a newly modified scalar term must vanish at every
   nonempty free subset. This follows from exact derivative cancellation on
   the left and from setting these derivative components to zero on the
   right. Thus one may first prove the scalar estimate and then use
   `Patching.difference_of_scalar_terms`. It approximates the finitely many
   free basis elements from both sides once, with error smaller than the
   desired contraction factor divided by the scalar lifting bound.
2. In §4 the kernel of the map on null sequences modulo $g$ requires
   **bounded division** by $g$. Coordinatewise divisibility alone would not
   suffice. The lower bound for multiplication supplies this estimate.
   Flatness is needed only from a noetherian side quotient. Alternatively
   `Patching.noetherian_modulo_cut` avoids this flatness step entirely.
   Include the principal generator in every tuple. The generated ideal is
   then finitely generated by noetherianity modulo that generator. Shift a
   small overlap error into a small side error by a power of the endpoint
   monomial, lift in that ideal, then shift the coefficients back on the
   overlap. This gives density of relations. Bounded difference lifting and
   iteration split them. The Banach scalar field here is the smaller $F$.
3. For §5 fix one nonzero term and take its minimum weight on the whole
   interval. Only finitely many terms have maximum weight at least half this
   positive number. At an irrational point retain **all** terms with the
   winning pair $(d,m)$, including ties among the $Y$-monomials. Shrinking
   for the remaining finite set gives a uniform gap, also at the one-sided
   endpoint $b$. This is the role of `Radii.dominant_packet`. After the
   variable change, degree zero is the unit case.

The additional argument in `Lifts`, `Scalar`, `Density`, `Overlap` and
`Difference` proves `Annulus.rational_cut` with no extra Tate variables.
For density of the empty components, take the correction at $a$ with
Laurent exponent zero. The auxiliary corrections disappear, so grouped
coefficients lift exactly. On the overlap the finitely many free coordinates
can then be approximated independently. The two endpoint monomials have
opposite exponents. Each has norm one on its side and tends to zero away
from the cut under iteration. For the difference map, lift a term with
nonnegative Laurent exponent on the left and the negative of a term with
negative Laurent exponent on the right. `corrected_free` and
`corrected_bounds` verify the cancellation and norm bounds used in point 1.
For the base of the induction, `Generators` and `OrdNoeth` give the
ordinary annulus a noetherian ring of definition. The two rational rays
give finitely many generators by taking residues modulo their denominators.
Integral Laurent polynomials are dense in the closed unit ball, which is
complete for the principal ideal generated by $\pi$. On a rational piece
crossing no threshold, restoring finitely many free variables gives a
finite extension even on integral models. Thus `strongly_noetherian_piece`
also applies to every rational singleton.

For a nonzero scalar component, `Annulus.finite_nonunits` finds finitely many exceptional radii by taking one polynomial
approximation valid at every radius. Near each irrational radius the
element is a unit on a whole neighbourhood. The Frobenius identity lifts
this statement from the empty component to the graph. `Radii.patch_intervals`
takes all interior cuts outside the exceptional set. `Patching.Cut.separate`
then splits each principal quotient as a product of the two side quotients.
`Annulus.piece_noetherian` proves the base case on all nondegenerate
subintervals with the endpoints prescribed in §5. `Annulus.noetherian_example`
combines this with the stalk obstruction on exactly the same domain.

The following steps complete the strong noetherianity proof.

* `ScalarField` takes the closed subring of series supported on the
  $\pi$-axis and killed by every derivative. Inversion preserves both
  conditions. The norm of these scalars is unchanged on every piece.
  This supplies a common complete nontrivially normed field for open
  mapping. In particular one need not make the full residue field act on
  the constrained graph.
* `Restricted` lifts the cut coefficientwise. Isometric gluing and a
  uniform bound for difference lifts preserve the null family condition.
  `Endpoints` uses the same shift on every coefficient. The proof of
  `rational_series_noetherian` uses the method of point 2 above. It
  applies to an arbitrary series, including one that is a nonunit on the
  overlap. No flatness assertion over the original ring enters.
* `SeriesPrincipal` slices a restricted family in the finite set of free
  indices. These operations are contractions, so the finite extension
  and retract argument of §5 carries over to restricted series.
* `Packet` chooses a coefficient of maximal scalar norm at the irrational
  point and a leading Laurent monomial of that coefficient. After dividing
  by that monomial every scalar coefficient differs from a constant by an
  element of norm strictly below one at the point. A common neighbourhood
  works by the null family property. At least one residue is nonzero.
  `Constants` raises the scaled coefficients to the $p$-th power so that
  the same bound holds in the graph norm. The constants now act by
  $a\mapsto a^p$ in the empty coordinate.
* `Distinguished` and `Reduction` use triangular substitution and
  Weierstrass division over this complete ultrametric ring. The quotient
  is finite over the restricted algebra in one fewer variable.
  `Strong` uses `patch_intervals` and the induction hypothesis on the
  smaller intervals. The equivalence `strongly_iff_global_series`
  transports the conclusion to Tau Ceti's actual completed algebras.
* `Analytic` proves rank one and sheafiness, then gives the conclusion
  directly for Tau Ceti's analytic adic spaces. In particular
  `adic_counterexample` allows any ring of integral elements on the
  example. The independent target `Question30.Counterexample` takes
  $A^+=A^\circ$ and asks for the local ring assertion for every pair of
  definition.

### Computing the dimension in Lean

For the ordinary rational annulus the Lean proof of the dimension bound
uses the integral model. Write $l=t/m$ and $r=h/m$ for integers $t\le h$
and $m>0$. In the closed unit ball $B$ the two monomials
$U=\pi^h T^m$ and $V=\pi^{-t}T^{-m}$ satisfy $UV=\pi^{h-t}$.
In $B/(\pi)$ their product is zero for $l<r$ and one for $l=r$. In either
case they are integral over $k[X]$ acting by $X\mapsto U+V$, since both
satisfy $Z^2-XZ+UV=0$. The $m$-th power of an integral monomial with
coefficient one is a product of a nonnegative power of $\pi$ and a
nonnegative power of $U$ or $V$. Therefore every integral Laurent
polynomial has integral image. The ideal $(\pi)$ is open, so density
gives integrality of the full special fibre. Its dimension is at most
one by incomparability.

The noetherian domain $B$ is $\pi$-adically complete, so $\pi$ belongs
to its Jacobson radical. The principal ideal dimension formula gives
$\dim B\le 2$. Every maximal ideal of $B[1/\pi]$ contracts to a prime of
the same height strictly below a maximal ideal of $B$, hence of height
at most one. For a rational $q=u/v$ in the interval, the substitutions
$\pi=S^v$ and $T=S^{-u}$ at $|S|=e^{-1/v}$ define a contractive map
annihilating $1-\pi^uT^v\ne0$. This proves dimension exactly one even
for rational singletons.

On each ordinary graph piece the empty coefficient map is onto, and
each element in its kernel has $p$-th power zero. Thus every prime
containing $g$ with $g_\varnothing\ne0$ corresponds to a nonzero prime
of the ordinary annulus and is maximal. The resulting principal quotient
is Artinian since it is noetherian. Patching at cuts avoiding the finite
nonunit locus proves the same for the full graph. Every quotient by a
nonzero ideal is a quotient of such a principal quotient. At the inner
endpoint, $1-\pi T$ has a horizontal lift, so the global domain has
dimension exactly one.

The relevant results are `Annulus.ordinary_dimension` in `OrdinaryDimension`,
`Annulus.ordinary_dimension_eq` and `Annulus.not_field` in `Specialization`,
and `Annulus.artinian_quotient` and `Annulus.dimension` in `Dimension`.

## 9. Computing the stalk in Lean

The formal proof obtains the union in §6 by factoring germs through complete
rings. This avoids a separate identification of the plus ring of every
outer annulus. Write $B_q=A_{[q,b]}(0)$ for a rational cut $a<q<b$, and
$u=\pi^{-h}T^{-L}$ for $q=h/L$ with $L>0$.

* [OuterChart.lean](../LocalPerfectoid/Questions/Q30/OuterChart.lean) proves
  that $A\to B_q$ is injective with dense image. Indeed, approximate the
  restriction to the overlap by a left section. Use a bounded lift of the
  remaining difference to obtain a pair agreeing exactly and glue it.
  This uses density on the singleton at the cut. For $\|x\|_{B_q}<\delta$
  the telescoping expansion writes $x=\sum_{i<N}u^i a_i$ with
  $\|a_i\|_A\le C_q\delta$ uniformly in $N$.
  [Extend.lean](../LocalPerfectoid/Questions/Q30/Extend.lean) uses open
  additive subgroups to deduce continuity in the right-hand norm for
  every continuous map from $A$ into a complete Hausdorff nonarchimedean
  ring in which the image of $u$ is power bounded. The map therefore
  extends to $B_q$. Applying this to a completed rational chart with $u$
  bounded gives one map $B_q\to S$ for each cut.
* Conversely, take any rational presentation containing the outer point.
  [Outer.lean](../LocalPerfectoid/Questions/Q30/Outer.lean) inverts its
  denominator on a sufficiently short outer interval. Each ordinary ratio
  has norm at most one at $b$. By irrationality its reduction there is a
  constant. Subtracting that constant gives a strict inequality which
  persists on a shorter interval. One rational cut suffices for the
  finitely many ratios. Frobenius kills the nonempty components of the
  graph ratios and proves power boundedness. The rational localization
  now maps to $B_q$. [Factor.lean](../LocalPerfectoid/Questions/Q30/Factor.lean)
  checks on a common refinement that the composite to $S$ gives the
  original germ. This step uses the universal property of the separated
  completed localization.
* [Thick.lean](../LocalPerfectoid/Questions/Q30/Thick.lean) constructs a
  single evaluation into the full square-free algebra over $R_b$. A
  nonzero constant coefficient gives a unit and a constant coefficient
  of norm at most one gives a power-bounded element, both by taking
  $p$-th powers. On each $B_q$ this evaluation agrees by density with
  coefficientwise evaluation, which is injective. Hence the evaluation
  of $S$ is injective and its image is precisely the union of the images
  of the $B_q$. This is `Annulus.stalk_model`.
* [LocalEval.lean](../LocalPerfectoid/Questions/Q30/LocalEval.lean) verifies
  that the scalar map induces the actual stalk valuation and is local.
  [OuterKernel.lean](../LocalPerfectoid/Questions/Q30/OuterKernel.lean)
  computes the scalar kernel on each piece. These finite lists for the
  countable set of cuts generate the maximal ideal. Every element of the
  ideal has zero $p$-th power, so every prime is maximal.
* The geometric sequences of §7 yield germs with zero scalar and the
  Kronecker matrix of singleton coefficients. [Products.lean](../LocalPerfectoid/Questions/Q30/Products.lean)
  proves that the coefficient indexed by any finite set in the product
  of the corresponding germs is one. This uses only the constant and
  singleton coefficients. Each power of the maximal ideal is therefore
  nonzero. [Cotangent.lean](../LocalPerfectoid/Questions/Q30/Cotangent.lean)
  proves linear independence over the residue field by lifting a finite
  relation to the maximal ideal and applying the singleton derivations,
  which kill its square. [Countable.lean](../LocalPerfectoid/Questions/Q30/Countable.lean)
  gives the matching upper bound. The argument does not identify the
  residue field with the completed endpoint field.

## 10. Uniformization and the ordinary stalk

Can the same example be made uniform by completing in the spectral topology? The following two calculations show exactly what this operation does at the distinguished point.

Let $F$ be the perfect ground field of characteristic $p$ used before adjoining the independent variables. Denote by $R$ the ordinary annulus with the resulting coefficient field. Write $e:A\to R$ for the empty coefficient. By the square-free multiplication rule and Frobenius, every nonempty coefficient of $g^p$ vanishes. The ordinary annulus norm is power multiplicative, so

$$
 \lVert g^p\rVert_A=\lVert e(g)^p\rVert_R=\lVert e(g)\rVert_R^p .
$$

In particular $g$ is topologically nilpotent if and only if $e(g)$ is. In the spectral topology a basis at zero is given by the multiples of the topologically nilpotent elements by the successive powers of a pseudouniformizer. Applying this description to both rings shows that $e$ induces on $A$ the spectral topology. Its image is [dense in the ordinary annulus](../LocalPerfectoid/Questions/Q30/Scalar.lean). This density statement concerns the empty coefficient only.

Thus [the uniformization of the graph](../LocalPerfectoid/Questions/Q30/UniformProjection.lean) is isomorphic to $R$ as a topological ring. The Lean theorem identifies the composite with the canonical map to the uniformization as $e$ itself. The point used in §9 is defined by evaluating this coefficient at $b$.

Let $x_b$ denote the corresponding ordinary endpoint. With $k$ now any coefficient field, the [ordinary stalk calculation](../LocalPerfectoid/Questions/Q30/OrdinaryStalk.lean) identifies the image of evaluation as

$$
 \mathcal O_{x_b}\ \simeq\
 \bigcup_{q\in\mathbf Q,\ a<q<b}
 \operatorname{im}\big(R_{[q,b]}\longrightarrow R_b\big).
$$

Indeed each right annulus supplies a map into the stalk by the universal property at the cut monomial. Conversely, for a rational datum containing $x_b$, its denominator is a unit on a sufficiently short right annulus and all the prescribed ratios there have norm at most one. Thus every germ comes from such an annulus. Evaluation is injective on each piece, hence on the stalk. It is local, so every nonzero germ is a unit. This proves the field assertion without assuming that the displayed union fills the completed field.

In particular the original maximal ideal with its infinitely many independent cotangent directions disappears at this endpoint. The [uniform example](Problem30Uniform.md) uses a new disc coordinate in characteristic two. Its nonnoetherian stalk is checked in Lean and its strong noetherianity is for review. The [nonreduced rational chart in Problem 7](NoetherianVariants.md) shows that uniformity alone does permit nilpotents on a chart.
