# Problem 39. A criterion using only denominator one

The [finite-module note](Problem39Modules.md) gives a comparison with algebraic blowups and a uniform refinement theorem. Here is a simplification of its intrinsic test. It applies with the same hypotheses, including arbitrary positive radii. The denominator exponents disappear from both sides of the test. The final version uses the full product list, as in the original test. We first allow a generating sublist and then remove that freedom by an explicit homotopy.

## The test

Fix the upper degree $j$. Pass to the reduction of the given ring and split off its connected factors. Discard field factors. On each remaining factor $B$ use the abstractly defined subring
$$
 S=\{s\in B:sD\subseteq D\},\qquad
 D=\{g\in B\setminus B^\times:1+g\text{ has roots in }B^\times\text{ of unbounded orders}\}.
$$
The identification $S=B^\circ$ is proved in §7 of the finite-module note. A list is finite, nonempty and has entries in $S$. It is admissible if it generates the unit ideal in $B$.

For a list $f=(f_i)_{i\in A}$ put $I=(f_i)S$ and use the complex of alternating arrays
$$
 C^k(f)=\{x:A^k\to I^k\text{ alternating}\},\qquad
 (d_f x)_{i_0\ldots i_k}=\sum_{t=0}^k(-1)^t f_{i_t}x_{i_0\ldots\widehat i_t\ldots i_k}.
$$
Alternation includes zero on repeated indices. In particular $C^0(f)=S$. A refinement consists of a map $p:E\to A$ and a list $u=(u_b)_{b\in E}$ for which
$$
             g_b=f_{p(b)}u_b,\qquad
             g\text{ is admissible},\qquad
             J=(g_b)S=I\,(u_b)S.
$$
The last equality says just that every $f_i u_b$ is a combination of entries of $g$ in $S$. Define
$$
    (P x)_{b_1\ldots b_k}
       =u_{b_1}\cdots u_{b_k} x_{p(b_1)\ldots p(b_k)}.
$$
The ideal equality ensures the entries land in $J^k$. The identity $g_b=f_{p(b)}u_b$ gives $d_gP=Pd_f$.

**Criterion.** There exists $w\in S\cap B^\times$ such that for each admissible $f$ there exists one refinement as above satisfying
$$
                wP(\ker(d_f:C^k\to C^{k+1}))
                     \subseteq d_g C^{k-1}(g)
                \quad (2\le k\le j+1).
$$
The criterion on every factor is equivalent, subject to the comparison and uniformity inputs below, to bounded torsion in positive integral cohomology through degree $j$. There is no further quantification over denominator levels. The modules are defined by finite arrays, which does not assert finite presentation over $S$. In particular this is not a decision procedure.

## Converting arbitrary denominators to denominator one

Given $m\ge1$ and $d=|A|$, choose $N\ge m$ with $N>d(m-1)$. Then
$$
           I^N=(f_i^m:i\in A)\,I^{N-m}.
$$
Indeed every product of $N$ generators contains some factor $f_i$ at least $m$ times. This works with zero divisors, including zero entries. Take $h_a$ to be all monomials of length $N-m$ in the entries of $f$, using $1$ for the empty product. The list $t_{i,a}=f_i^m h_a$ generates $I^N$. On degree-$k$ arrays the map
$$
 x_{i_1\ldots i_k}\longmapsto
       h_{a_1}\cdots h_{a_k}x_{i_1\ldots i_k}
$$
carries the level-$m$ complex of $f$ to the level-one complex of $t$. Its target entries are in $I^{Nk}$ and it commutes with the differential.

This map represents the same class on the blowup. Indeed the Rees ring for $I^N$ is the $N$th Veronese of that for $I$. The chart of $t_{i,a}$ maps into chart $i$, as the ratio $f_l/f_i$ can be written with numerator $f_l f_i^{m-1}h_a$ over $t_{i,a}$. Rewriting a fraction with denominator $f_i^m$ over the new chart multiplies its numerator by $h_a$. This gives exactly the displayed formula on intersections, by multiplication in all slots. Empty charts cause no difficulty.

## Why the test suffices

Use the comparison of §4 and the Čech description of §3 of the finite-module note. A positive-degree class on an algebraic blowup has a cocycle representative at some denominator level $m$. Convert that representative to level one as just proved. Apply the criterion to this new list. For any refinement allowed by the criterion, the blowup of $J=I(u_b)$ is a product refinement. Its $g_b$-chart maps to the $f_{p(b)}$-chart because $f_i u_b\in J$ for every $i$. On that chart the map on numerator arrays is $P$, by clearing denominators. Hence $w$ kills the original class in the colimit. This implication only uses the comparison theorem.

## Why the test is necessary

Here we use the additional uniformity input, test (7) of §6 and its extension in §8 of the finite-module note. Apply that test at source level $1$. For a fixed $f$ it supplies a product list $s_{i,a}=f_i h_a$ and a target level $r\ge1$, common to all classes and all the specified degrees. Write $K=(h_a)$. After multiplication by the common $w$, the image of each cocycle is a boundary at level $r$ for $s$. Its numerator in each slot has acquired the factor $f_i^{r-1}h_a^r$.

Choose $N\ge r$ with $N>(\#s)(r-1)$, and take $l_b$ generating $(IK)^{N-r}$ as above. Convert these target boundaries to level one on
$$
        g_{i,a,b}=(f_i h_a)^r l_b,
        \qquad u_{i,a,b}=f_i^{r-1}h_a^r l_b.
$$
Use projection to $i$ for $p$. Then $(g)=(IK)^N$, and every $f_{i'}u_{i,a,b}$ belongs to $(IK)^N$. The converse inclusion $(g)\subseteq I(u)$ follows from $g=f_p u$. Thus this is an allowed refinement. The composite numerator map multiplies each slot by precisely $u_{i,a,b}$, as required.

## The full product list also works

There is an even simpler equivalent test. Quantify over admissible $f$ and ask for one admissible list $g$, with no extra data or conditions. Replace the refinement above by **all** products $t_{i,b}=f_i g_b$. Ask for
$$
 w\bigg(\prod_{s=0}^{k-1}g_{b_s}\bigg) z_{i_0\ldots i_{k-1}}
       =(d_t c)_{(i_0,b_0),\ldots,(i_{k-1},b_{k-1})},
 \qquad c\in C^{k-1}(t),
$$
for every $z\in C^k(f)$ with $d_f z=0$ and $2\le k\le j+1$. Again one $g$ works throughout this range. Neither side requires any denominator exponent beyond one.

Every full product list is a refinement of the previous kind. For the converse let $g_b=f_{p(b)}u_b$ be a refinement as in the preceding argument. Put $J=(g_b)$ and $U=(u_b)$, so $I U=J$. On $t=fg$ use two maps from the $f$ arrays. On each slot $a=(i,b)$ the first map $A$ uses index $i$ and multiplier $A_a=g_b$. The second $B$ uses index $p(b)$ and multiplier $B_a=f_i u_b$. Both multipliers belong to $J$. Since the second map factors through $g$ by multiplying the slots by the respective $f_i$, $wBz$ is a boundary. It remains to compare these two choices of index.

Order the pairs arbitrarily. On an increasing tuple $a_s=(i_s,b_s)$ of length $k-1$, with $p_s=p(b_s)$, put
$$
 (Kz)_{a_0\ldots a_{k-2}}
 =\sum_{r=0}^{k-2}(-1)^r
   \bigg(\prod_{s<r} A_{a_s}\bigg) u_{b_r}
   \bigg(\prod_{s>r} B_{a_s}\bigg)
   z_{i_0\ldots i_r\,p_r\ldots p_{k-2}} .
$$
Extend by alternation and put $K=0$ on arrays with just one index. The coefficients are integral because
$$
                   I^k J^{k-2} U=(IJ)^{k-1}.
$$
On increasing tuples the prism identity gives
$$
                 d_t K z+K d_f z=Bz-Az.
$$
Indeed omitting a slot other than the doubled one gives opposite terms, since $f_{i_s}A_{a_s}=t_{a_s}=f_{p_s}B_{a_s}$. The two omissions at the doubled slot contribute successive differences, using $f_{i_r}u_{b_r}=B_{a_r}$ and $f_{p_r}u_{b_r}=A_{a_r}$. They telescope to the two end terms. Both sides are alternating, so this calculation suffices. No division by a denominator or an integer occurs. It follows that $wAz$ is also a boundary.

## A variant requiring only the comparison

If the refinement may depend on the individual cocycle and degree, the same criterion is equivalent under the comparison alone. Indeed, an individual class killed by $w$ in the colimit becomes zero on some product refinement. Vanishing in that blowup's Čech complex is witnessed at a finite denominator level, since a boundary uses finitely many entries and equality in the localized rings is witnessed by increasing the denominator. Apply the target conversion above to this one boundary. The sufficiency proof is unchanged. Thus the finiteness and uniformity arguments are only needed to put the choice of refinement before the quantifiers over all degrees and cocycles.

## Scope of the formalisation

[The Lean file](../../LocalPerfectoid/ThirtyNine.lean) works over arbitrary commutative rings in namespace `ScottishThirtyNine`.

* `refinement_equations` interprets annihilation on the cohomology of the numerator complex as explicit boundary equations. The construction checks the weighted differential, its square, alternation including in characteristic two, and the ideal powers.
* `diagonal_reduction` proves the pigeonhole ideal equality. `diagonalPull_cycles` converts source cocycles to denominator one. `ratio_ideal` and `diagonal_ratio` verify the ideal and factorization conditions on the new refinement. `level_one_equations` converts the target boundary test to denominator one.
* `finite_refinement_iff` proves uniform refinement for a directed limit of finite modules. `uniform_refinement` allows finite generation up to a scalar. `single_level_iff` separately compares a colimit test and individual level maps whose kernels and cokernels have uniform annihilators.

The mathematical application uses the separate proofs in the finite-module note for the analytic comparison, the recovery of the power-bounded subring, and the uniformity input. The additional prism homotopy, the passage to blowups and the identification with adic sheaf cohomology remain outside the Lean result.
