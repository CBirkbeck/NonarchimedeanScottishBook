# Finite étale ascent of stable uniformity for Tate rings

The [verified binary proof](../Problem9Tate.md#6-binary-proof-for-analytic-huber-rings-in-lean) now covers arbitrary analytic bases. This earlier proof for review records a different argument.

**Draft for review. No Lean verification.** The [counterexample for general Huber pairs](Problem9.md) uses nonanalytic points. This note examines what happens if all points are analytic.

**Proposed theorem (Problem 9, Tate case).** Let $A$ be a stably uniform complete Tate ring and $B$ a finite étale $A$-algebra with its finite-module topology. Then $B$ is stably uniform.

This note gives a proof for review. Its inputs are Berkovich's spectral formula, the strict Čech acyclicity of rational covers of stably uniform Tate affinoids, and finite étale ascent of ordinary uniformity. See Kedlaya and Liu, [*Relative p-adic Hodge theory. Foundations*](https://arxiv.org/pdf/1301.0792), Theorems 2.3.10, 2.4.23, 2.8.10 and Proposition 2.8.16(b). All the Banach norms used over a Tate ring can be chosen with a common topologically nilpotent unit acting by a constant scaling factor. For example, use the gauge from powers of this unit against a ring of definition containing it. For a uniform ring the associated spectral norm has the same property by the power-limit formula and gives the original topology.

## 1. A primitive polynomial

Suppose $R$ is any complete uniform Tate ring, with spectral norm. Suppose
$P\in R^\circ[T]$ has a coefficient equal to 1, has unit leading coefficient in $R$, and admits a Bézout identity
$UP+VP'=1$ over $R[T]$. Then $R\langle T\rangle/(P)$ is uniform. No stable uniformity hypothesis is required in this step.

Indeed, multiplication by $P$ is isometric for the Gauss norm. Apply the Gauss lemma at each point of the Berkovich spectrum $M(R)$ and take suprema. In particular its image is closed.

Write $d=\deg P$. For each $N\ge0$, multiplication

$$
  P:R^\circ[T]_{\le N}\longrightarrow R^\circ[T]_{\le N+d}
$$

has an $R^\circ$-linear left inverse $L_N$. Over every residue field the multiplication is injective because one coefficient is 1. Its maximal minors therefore generate the unit ideal, so the required left inverse is a linear combination of the corresponding adjugate matrices. The residual operator $D_N=1-P L_N$ has integral entries and norm at most 1. Consequently, for $h$ of degree at most $N+d$, over every complete valued extension of a fibre at $y\in M(R)$, the Gauss norm of $D_N h$ equals

$$
        \inf_{\deg q\le N}\|h-Pq\| .
$$

The lower bound follows from contractivity and the annihilation of the image, and the upper bound by taking $q=L_N h$. This statement is independent of the chosen left inverse.

Fix a polynomial $h$, and let $s$ denote its spectral seminorm in the quotient. For each $y$ pass to a finite splitting field of the image of $P$ over $\mathcal H(y)$. The roots are distinct. The roots outside the unit disc contribute only units in the Tate algebra. Modulo $P$ the polynomial $h$ therefore agrees with

$$
  \sum_{P(\lambda)=0,\ |\lambda|\le1}
   h(\lambda)\frac{P(T)}{(T-\lambda)P'(\lambda)}.
$$

Every $|h(\lambda)|\le s$, every $|P'(\lambda)|^{-1}\le \|V\|$, and $P(T)/(T-\lambda)$ has norm 1. By approximating the quotient of the difference by $P$ with polynomials, this gives

$$
  \inf_N \|D_N h\|_y\le \|V\|s.
$$

For $N\ge\deg h$, these functions of $y$ are continuous and decreasing. Compactness supplies a single $N$ with $\|D_N h\|_y<\epsilon$ simultaneously for any $\epsilon>\|V\|s$. Taking suprema proves that the quotient norm is bounded by $\|V\|$ times the spectral seminorm. Density of polynomials proves the claim.

In particular, if $b\in R$ is any root of such a polynomial, then $R\langle T\rangle/(T-b)$ is uniform. Indeed, writing $P=(T-b)Q$ gives $Q(b)=P'(b)$ a unit, so this is a direct factor by the Chinese remainder theorem. Multiplication by $T-b$ has closed image and is injective, by the estimate $\|h\|=\|Ph\|\le \|Q\|\cdot\|(T-b)h\|$.

## 2. Rational charts over a suitable cover of the base

Fix a rational chart of $B$ with denominator $g$ and numerators $f_1,\ldots,f_m$ generating the unit ideal. Include the denominator among the numerators if needed. Choose a sufficiently large power $q$ of a topologically nilpotent unit $\varpi$ of $A$ so that $q=\sum c_i f_i$ with $c_i\in B^+\subseteq B^\circ$. This makes $q$ a redundant numerator. Form successively

$$
 C_0=B,\qquad C_1=B\langle X\rangle/(gX-q),\qquad
 C_{i+1}=C_i\langle T_i\rangle/(T_i-f_i/g).
$$

In $C_1$, $g$ is invertible since $q$ is a unit. Use separated completed quotients if needed. The last ring is the prescribed rational chart by the universal property.

For each point $y$ of the base adic spectrum the residue field of the support is infinite because $A$ is Tate. Choose a single element $a\in B$ whose geometric values separate the finitely many points of the geometric fibre. This is possible by primitive element over the residue field and clearing denominators. Split the base by the finitely many idempotents for constant rank. A rank-zero piece is immediate. Choose

$$
 g'=g+q\delta,\qquad \delta=\varpi^N a+\varpi^L
$$

with $N,L$ sufficiently large so that $\delta$ is topologically nilpotent and $g'$ has distinct nonzero values on the geometric fibre. The powers of $\varpi$ are distinct there, and there are finitely many forbidden choices for each step. The first equation gives the same completed ring on replacing $g$ by $g'$, via the automorphism $X\mapsto X/(1+\delta X)$ of the Tate algebra. Also $g'/g=1+\delta X$ is a unit with both it and its inverse power-bounded. For each $i$, the equation adjoining $f_i/g$ as a power-bounded element thus gives the same ring as adjoining

$$
 b_i=f_i/g'+\varpi^{N_i}a
$$

for any sufficiently large $N_i$, by rescaling and translating the variable. Choose the $N_i$ so that the values of each $b_i$ are distinct on the fibre. Set $b_0=q/g'$.

We can shrink to a rational neighbourhood of $y$ on which the rank is constant, $g'$ is a unit and all characteristic polynomials of $b_0,\ldots,b_m$ have invertible discriminant. This uses the norm of $g'$ and the discriminants, all nonzero at $y$, and rational neighbourhoods inverting each such element. For a nonvanishing determinant $d$, take $|\varpi|^j\le |d|\ne0$ for sufficiently large $j$, then use the adjugate formula. Shrink again by choosing a coefficient of maximal value at $y$ for each polynomial and adjoining the ratios of the other coefficients to this one. The monic coefficient ensures the chosen coefficient becomes invertible. Divide each polynomial by its chosen coefficient. Thus the polynomials satisfy precisely the conditions in §1 over this base chart and continue to do so after any continuous base change. The unit leading coefficient here means invertible in the ring and need not have absolute value 1.

Take a finite such rational cover of the base. On every finite intersection $U$, start with the uniform ring $B_U=B\otimes_A A_U$, uniform by finite étale ascent of ordinary uniformity. Applying §1 successively to $b_0,\ldots,b_m$ proves that every stage $C_{i,U}$ formed there is uniform. At each stage the original equation is a strict injective multiplier. Indeed the first equation differs from $T-b_0$ by a coordinate change and a unit, and the later equations differ from $T-b_i$ by such changes.

## 3. Descending the successive charts

The augmented Čech complex of $U\mapsto B_U$ for the chosen cover is strictly exact. It is a finite projective summand of a finite sum of base Čech complexes, and strictness follows from the open mapping theorem for complete Tate modules. We show inductively that the augmented complex for $U\mapsto C_{i,U}$ is strictly exact and $C_i$ uniform, starting with $C_0=B$.

Adjoining a Tate variable to a strictly exact finite complex preserves strict exactness, by lifting null sequences coefficientwise with uniform control. Let $D^\bullet$ be the unaugmented Čech complex so obtained for the current stage. The next equation $F$ acts on it by a termwise strict injection by §2. There is a short exact sequence of complexes

$$
 0\to D^\bullet\xrightarrow{F}D^\bullet\to
       \check C^\bullet(C_{i+1,U})\to0.
$$

The long exact sequence gives vanishing in positive degrees and identifies degree zero with $C_i\langle T\rangle/F C_i\langle T\rangle$. In particular the ideal is closed, being the kernel of the continuous map from $C_i\langle T\rangle$ into the finite product of complete local quotients. Thus the algebraic quotient here already equals the separated completed quotient $C_{i+1}$. The map onto the closed subspace of compatible tuples is open by the open mapping theorem. Hence $C_{i+1}$ is a closed topological subring of a finite product of uniform Tate rings sharing the parameter $\varpi$, and is uniform. The resulting augmented complex is strictly exact by the same open mapping argument. This finishes the induction.

## 4. Extension to complete analytic Huber rings

Let $(A,A^+)$ be complete, analytic and stably uniform. For a ring of definition $A_0$ and ideal of definition $I$, analyticity means $IA=A$. Let $B/A$ be finite étale with the finite-module topology. Fix a rational domain of $B$ with generators $g,f_1,\ldots,f_m$. These generate the unit ideal, since they generate an open ideal and $I^n A=A$. Include $g$ among the numerators if needed.

### Topological facts

For a continuous surjective $A$-linear map $u:M\to N$ between complete Hausdorff metrizable topological $A$-modules with a basis of open additive subgroups, $u$ is open. For any open subgroup $W\subset M$, each $x\in M$ satisfies $I^n x\subset W$ for some $n$. Hence

$$
N=\bigcup_{n\ge0}\{y:I^n y\subset\overline{u(W)}\}.
$$

These are closed subgroups, so one is open by Baire. Write $1=\sum_j a_j s_j$ with $s_j\in I^n$ and $a_j\in A$. There is an open neighbourhood whose images under all $a_j$ lie in this open subgroup. Summing the $s_j a_j$ shows that $\overline{u(W)}$ is a neighbourhood of zero. To remove the closure, take a decreasing basis $W_k\subset W$ of open subgroups, choose arbitrarily small neighbourhoods $V_k\subset\overline{u(W_k)}$ tending to zero, and lift each $y\in V_0$ successively up to errors in $V_{k+1}$ by terms in $W_k$. The series of lifts converges in the closed subgroup $W$.

The same unit-ideal identity implies that continuous maps out of analytic Huber rings preserve bounded subsets. For a bounded subset $S$ of the source and an open bounded subring $D$ of the target, choose $n$ such that $I^nS$ maps into $D$. The image of $S$ lies in $\sum_j a_jD$, a bounded set. In particular power-bounded elements remain power-bounded. A subring with the induced topology inherits boundedness of any subset bounded in the larger ring, by intersecting open neighbourhoods with the subring.

### The double complex

Choose a finite rational Tate cover of the base and refine each member by the finite rational cover from §2 of the Tate argument for the chosen generators. Every nonempty finite intersection $U$ lies in a chart of the refinement and inherits its choices. Put $B_U=B\otimes_A A_U$. By [Kedlaya, *Sheaves, stacks, and shtukas*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/bhatt%2B.pdf#page=67), Theorems 1.2.13 and 1.3.4, and their application to rational subdomains, the augmented Čech complex of $B_U$ is exact. All maps are strict by the open mapping argument above, applied to the maps onto the closed kernels. Adjoining finitely many restricted variables preserves this strict exactness by lifting null families coefficientwise. The coefficient topology on restricted series uses the same open coefficient subgroup for every monomial.

Set $R=B\langle T_1,\ldots,T_m\rangle$, $F_i=gT_i-f_i$, and set $R_U=B_U\langle T_1,\ldots,T_m\rangle$. We claim the local identities

$$
H_j(K_{R_U}(F_1,\ldots,F_m))=0\quad(j>0),\qquad
R_U/(F_1,\ldots,F_m)\text{ is a complete uniform Tate ring.}
$$

Indeed on $U$ use the **local** redundant numerator $q=\sum c_i f_i$ from the Tate argument and adjoin a variable $X$. For the ordered sequence $gX-q,F_1,\ldots,F_m$, each multiplication on the preceding quotient is strictly injective by §§1–2 of the Tate argument. The unused variables cause no issue because restricted variables preserve strict exactness. After the first equation, $g$ is a unit so that $F_i$ differs from the equation of §2 by a unit. Hence the enlarged Koszul complex is acyclic in positive degrees, with complete uniform degree-zero quotient. This also covers the case when an intermediate ring is zero.

The original Koszul complex is a retract of the enlarged one. Include the old generators, and retract by

$$
X\longmapsto \sum_i c_i T_i,\qquad e_0\longmapsto \sum_i c_i e_i,\qquad e_i\longmapsto e_i\ (i>0).
$$

This substitution converges because the coefficients are power-bounded. It respects the differential by $g\sum c_iT_i-q=\sum c_iF_i$. On degree-zero quotients the maps are inverse, since $g$ is a unit in the enlarged quotient and $g(X-\sum c_iT_i)=0$. The maps are continuous for the quotient topologies. Thus the old ideal is closed and the local fact follows. This step removes any need for a common global topologically nilpotent unit.

Form the bounded double complex of the **unaugmented** alternating Čech complex of $U\mapsto K_{R_U}(F_1,\ldots,F_m)$, with the Koszul complex placed in nonpositive cohomological degrees. Taking Čech cohomology first gives the global Koszul complex over $R$, supported in degrees at most zero. Taking Koszul cohomology first gives the Čech complex of the local complete uniform quotients, supported in degrees at least zero. The two computations therefore identify the global algebraic quotient $R/(F_i)$ with the compatible families of local quotient elements. The comparison in degree zero is restriction because both edge maps are the natural augmentations in the two directions.

The global ideal is closed as the kernel of restriction to the product of local complete quotients. The induced surjection onto the closed submodule of compatible families is open by the analytic open mapping argument. Hence the global quotient is complete with the induced topology. It represents the prescribed rational localization since $g$ is a unit in the quotient by the unit-ideal identity for $g,f_i$, the ratios are power-bounded, and the inverse maps are the canonical maps given by substitution and completion. Equivalently one can compare the coefficient subring with the completed ring of definition generated by the ratios. Its power-bounded elements form a bounded set by the embedding into a finite product of uniform rings. This is the proposed argument for stable uniformity for complete analytic Huber pairs.
