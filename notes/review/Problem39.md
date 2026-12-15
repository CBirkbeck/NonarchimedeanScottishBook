# Problem 39. A criterion using powers of finitely generated ideals

A different [intrinsic criterion using simultaneous unit tests](../Problem39Intrinsic.md) is proved in Lean for Tate affinoids, including nonreduced ones. See also the [finite-module version](Problem39Modules.md), which makes the choice of a refinement uniform over cohomology classes.

**Proposed answer.** The condition can be expressed in the abstract ring $A$, without choosing a norm, a coefficient field, a ring of definition, a plus-ring or a pseudo-uniformizer. The test below uses roots of units, products and powers of finitely generated ideals, and solvability of finite systems of linear equations with ideal-membership conditions. It is a uniform criterion quantified over finite lists of arbitrary length. It does not purport to give a finite algorithm or identify a familiar class of singularities. The proof works in both characteristics and detects all degrees through any prescribed $j$. This is a mathematical proof for independent review, without Lean verification.

Throughout, as for the Tate affinoids in the question, the ground field $K$ is complete and nontrivially valued. The argument includes the usual strictly affinoid algebras. We also give the details for general affinoid radii. The cohomology is on the adic space itself, with the usual topology.

## 1. The test, stated entirely in ring language

Take the reduction of the given ring and split it into its finitely many connected factors. A field factor always passes. On each other connected factor $B$, define
$$
 D=\{g\in B\setminus B^\times:
     \text{for arbitrarily large positive integers }n,\ 1+g=v^n\text{ for some }v\in B^\times\},
 \qquad S=\{b\in B:bD\subseteq D\}.
$$
We will prove that $S$ is a subring. In the test, an *admissible list* is a nonempty finite list $f=(f_i)$ of elements of $S$ which generate the unit ideal in $B$. Write $I=(f_i)S$. An array called alternating changes sign under transposition and is zero on a tuple with repeated indices, including in characteristic two.

Require that there exist **one** $w\in S\cap B^\times$ with the following property for every $q=1,\ldots,j$.

Take any admissible list $f$, any integer $m\ge1$, and any alternating array
$$
 c_{i_0\ldots i_q}\in I^{(q+1)m},\qquad
 \sum_{k=0}^{q+1}(-1)^k f_{i_k}^m c_{i_0\ldots\widehat{i_k}\ldots i_{q+1}}=0 .
 \tag{1}
$$
There must exist another admissible list $h=(h_a)$, an integer $r\ge m$ and an alternating array, indexed by pairs $\ell=(i,a)$,
$$
 b_{\ell_0\ldots\ell_{q-1}}\in (IJ)^{qr},\qquad J=(h_a)S,
$$
satisfying, for all tuples of pairs $\ell_k=(i_k,a_k)$,
$$
 \sum_{k=0}^{q}(-1)^k (f_{i_k}h_{a_k})^r
 b_{\ell_0\ldots\widehat{\ell_k}\ldots\ell_q}
 =
 w\left(\prod_{k=0}^{q} f_{i_k}^{\,r-m} h_{a_k}^{\,r}\right)c_{i_0\ldots i_q}.
 \tag{2}
$$
The hat denotes omission. Use the convention $z^0=1$. All equations are equations in the given ring factor. Even membership in a power of the indicated ideal is just a finite linear combination of products of entries with coefficients in $S$.

**Theorem.** For any allowed $A^+$ all the groups $H^q(\operatorname{Spa}(A,A^+),\mathcal O^+)$, $1\le q\le j$, are each killed by a topologically nilpotent unit if and only if every connected factor above passes the test.

Here is a more recognizable algebraic description for readers using schemes. For a reduced affinoid $B$, put $S=B^\circ$. Form all blowups of $\operatorname{Spec}S$ in finitely generated ideals becoming the unit ideal over $B$. In each positive degree through $j$, every structure-sheaf cohomology class on such a blowup must become zero after multiplying by one fixed $w\in S\cap B^\times$ and pulling back to some further blowup obtained by multiplying ideals. The further ideal may depend on the class. Equations (1) and (2) remove all schemes and sheaf cohomology from this description. The first part of the proof removes even the analytic notation $B^\circ$.

## 2. Recovering the required subring of the abstract ring

For a connected reduced affinoid algebra $B$ which is not a field, we claim
$$
 D=B^{\circ\circ}\setminus B^\times,\qquad S=B^\circ .
 \tag{3}
$$
Use the spectral norm $\rho$ in the proof. It is equivalent to the Banach norm on a reduced affinoid. Then $B^\circ=\{\rho\le1\}$ and $B^{\circ\circ}=\{\rho<1\}$. If $\rho(g)<1$, the unit $1+g$ has $n$-th roots for arbitrarily large integers $n$ invertible in the residue field. Indeed the formal equation $(1+Z)^n=1+T$, with $Z(0)=0$, has a solution by recursion over the valuation ring, and it can be evaluated at $g$.

Conversely let $g\in D$. Its vanishing locus in the Berkovich spectrum $M(B)$ is nonempty, since it is a nonunit and the quotient by its proper closed ideal has nonempty spectrum. Consider the affinoid domain $|g|\le1$, with algebra $C$, and its reduction $\widetilde C=C^\circ/C^{\circ\circ}$. On this domain all the chosen roots of $1+g$ have spectral norm at most one. Consequently $1+\bar g$ has roots of arbitrarily high orders in $\widetilde C$.

For strict affinoids the reduction is a reduced algebra of finite type over the residue field $\widetilde K$. The following argument only needs that it embed into such an algebra. This also holds with arbitrary radii. Indeed one can extend the coefficient field to a Gauss field $K_s$ obtained by adjoining finitely many free radii spanning the given radii modulo the divisible closure of $|K^\times|$, so that the extension of $C$ is strict. The free radii give $\widetilde K_s=\widetilde K$ by unique leading terms. The map on reductions is injective since the spectral seminorm is preserved. For this last fact the Gauss expansion of the scalar extension, with the constant coefficient projection, gives an isometric embedding for the Banach norms and hence for the spectral seminorms by taking powers.

In a finitely generated field extension of a field $k$, an element admitting roots of arbitrarily high orders in the extension is algebraic over $k$. Otherwise include the element in a transcendence basis. The extension is finite over the resulting rational function field, whereas adjoining an $n$-th root of that basis element has degree $n$ by Eisenstein. Applying this to each irreducible component of the finite type reduced algebra gives a nonzero polynomial over $\widetilde K$ annihilating $\bar g$, by taking a product over the components. Since the reduction is reduced, we may discard repeated irreducible factors. The polynomial has zero as a root by evaluation at a zero of $g$. Thus we can lift it in the form $TQ(T)$, where $Q\in K^\circ[T]$ and $|Q(0)|=1$. Then on the whole domain $|g|\le1$,
$$
                       |gQ(g)|\le c<1 .
$$
Wherever $|g|<1$ we have $|Q(g)|=1$, so $|g|\le c$. Hence $\{|g|<1\}$ is both open and closed in $M(B)$, and nonempty. It is all of $M(B)$ because $B$ is connected. Equivalently, a gap between $c$ and 1 would split the affinoid into two disjoint affinoid domains by a Laurent cut at a radius in $\sqrt{|K^\times|}$, giving an idempotent by Tate's theorem. This proves the first equality in (3).

Multiplication by any element of $B^\circ$ preserves $D$. For the converse choose a nonunit nonzerodivisor $d$ of $B$. Such an element exists since a connected reduced noetherian ring which is not a field has a maximal ideal strictly larger than each minimal prime it contains, and then one uses finite prime avoidance. Scale $d$ by a nonzero small scalar to arrange $d\in D$. If $bD\subseteq D$, then $\rho(b^n d)<1$ for every $n\ge0$. Multiplication by $d$ is a continuous bijection of Banach spaces $B\to dB$, since ideals in an affinoid algebra are closed. Its inverse is bounded by open mapping. The powers of $b$ are therefore bounded. This proves (3).

## 3. Exact comparison with algebraic blowups

We first work with a reduced affinoid $B$, an arbitrary plus-ring $R=B^+$, and $X=\operatorname{Spa}(B,R)$. Fix a scalar $\pi$ with $0<|\pi|<1$. Since $R$ is open and integrally closed in $B$, it contains every topologically nilpotent element, by taking a sufficiently high power. Thus
$$
          \pi B^\circ\subseteq R\subseteq B^\circ,
          \qquad B=R[1/\pi].
$$
In particular $R$ is a bounded open ring of definition. For this section an admissible list is in $R$, generating the unit ideal in $B$, or equivalently generating an ideal containing some power of $\pi$.

For each such list with ideal $I$, let $Y_I=\operatorname{Bl}_I(\operatorname{Spec} R)$, and let $Z_I=V(\pi)$ in $Y_I$. Use the directed family which refines a list by multiplying it with another list, taking all pairwise products. Formally one can use the directed set of finite multisets of lists ordered by inclusion and take the product list at each stage. The empty product is $(1)$. The affine charts of $Y_I$ are
$$
                  R[I/f_i]\subset R[1/f_i].
 \tag{4}
$$
The product chart for $f_i h_a$ maps to the chart for $f_i$ since $f_j/f_i=(f_jh_a)/(f_i h_a)$. These maps glue. Indeed they agree after inverting $\pi$, which is schematically dense since $\pi$ remains a nonzerodivisor in each chart, and the target is separated. All transition maps are quasi-compact, for instance by separatedness of the target over the base and quasi-compactness of the source over the base. In particular on special fibres these are spectral maps of spectral spaces.

We will prove the canonical comparison
$$
 H^q(X,\mathcal O^+)
       \simeq \varinjlim_I H^q(Y_I,\mathcal O_{Y_I})\qquad (q\ge1).
 \tag{5}
$$
We supply the details since completion, the choice of plus-ring, and nonnoetherian models could otherwise obscure the criterion.

### Centers on the algebraic blowups

As a topological space,
$$
                     X\simeq\varprojlim_I Z_I . \tag{6}
$$
Given a continuous valuation bounded by one on $R$, choose a generator $f_i$ of largest value in the list. Its value is nonzero. The center on (4) is given by the elements of value strictly less than one, and lies in $Z_I$. These centers are independent of the choice by the overlap formulas. The inverse image of the chart is precisely the rational domain where $f_i$ has largest value. An additional principal open condition in (4) for a fraction $a/f_i^r$ is the requirement $|a|=|f_i|^r$ on this domain. This gives a quasi-compact open, since on the chart $|f_i|$ has a lower bound $|\pi|^N$ with $\pi^N\in I$. All rational domains occur as chart inverse images by clearing scalar denominators in a rational presentation. This proves continuity and the assertion about the topology, and also injectivity since $X$ is $T_0$.

For surjectivity fix a compatible family of centers $z_I$. Put
$$
           L=\varinjlim_I\mathcal O_{Y_I,z_I},\qquad
           P=\bigcap_{n\ge1}\pi^n L .
$$
The ring $L$ is local, $\pi$ is a nonunit nonzerodivisor, and each $x\in L$ can be expressed as $a/b$ for $a,b\in R$ with $b$ dividing a power of $\pi$ in $L$. Indeed a fraction in a chart local ring can be written $(a/f_i^r)/(b/f_i^r)$ with denominator a local unit. The element $f_i$ divides a power of $\pi$ there because $\pi^N\in I$. In particular $b$ is regular.

Every $x=a/b$ is comparable by divisibility with $\pi^n$ in $L$. To see this take the blowup of $(a,b\pi^n,\pi^{m+n})$ for $b\mid \pi^m$ in $L$. This ideal becomes principal in $L$ and equals $b(x,\pi^n)L$. Cancel $b$, then use that a principal ideal in a local ring generated by two elements and containing a nonzerodivisor is generated by one of them. Thus any $x\notin P$ divides some power of $\pi$. Products of two such elements have the same property and cannot lie in $P$, so $P$ is prime. For two elements $x=a/b,y=c/d$ outside $P$ use the blowup of $(ad,bc,\pi^M)$, choosing $M$ so large that $ad\mid\pi^M$ in $L$. Cancel $bd$ as before to get comparability. Consequently $L/P$ is a valuation ring, with powers of $\pi$ cofinal toward zero. The map
$$
              B=R[1/\pi]\longrightarrow\operatorname{Frac}(L/P)
$$
therefore defines a continuous valuation bounded by one on $R$. Its centers are the prescribed ones because the maps from the chosen local rings to $L/P$ are local. This proves (6).

### The sheaf of fractions modulo integral elements

On $Y_I$ put
$$
 \mathcal F_I=\mathcal O_{Y_I}[1/\pi]/\mathcal O_{Y_I}.
$$
This sheaf is supported on $Z_I$ and is the direct image of its restriction there. Write $p_I:X\to Z_I$ for the projections. There is a canonical isomorphism of sheaves of abelian groups
$$
       \varinjlim_I p_I^{-1}(\mathcal F_I|_{Z_I})
                  \simeq \mathcal O_X/\mathcal O_X^+. \tag{7}
$$
A chart fraction maps to its analytic fraction on the corresponding rational domain. Elements of the chart ring have value at most one there. Localizing at a principal open of the chart just inverts an element of value one on its inverse image. Such a fraction has an analytic inverse there by the rational localization property. Hence these maps give a compatible map to the right hand side.

At a point with local colimit $L$ as above the source stalk is $L[1/\pi]/L$. If $a/\pi^n$ with $a\in L$ maps to zero, its value at the point is at most one. By the valuation description this means $a\in\pi^nL+P=\pi^nL$, proving injectivity. Conversely every analytic germ can be represented on a rational neighborhood corresponding to a chart (4), and approximated there by elements of $B[1/f_i]$. This ring maps to $L[1/\pi]$, as $f_i$ divides a power of $\pi$ in $L$. Sufficiently close approximations have integral error because a rational chart's ring of definition maps into its integral sections. This proves surjectivity on stalks. In particular the use of uncompleted algebraic fractions in (7) is exact.

Cohomology commutes with this filtered system on the inverse limit of spectral spaces by the Stacks Project, Lemma 20.19.3. A closed embedding has exact direct image preserving injectives. Thus (6) and (7) give
$$
 H^p(X,\mathcal O_X/\mathcal O_X^+)
       \simeq\varinjlim_I H^p(Y_I,\mathcal F_I)\quad(p\ge0).
 \tag{8}
$$
The sheaf $\mathcal O_X$ has global sections $B$ and no higher cohomology by Tate acyclicity. Likewise $\mathcal O_{Y_I}[1/\pi]$ has global sections $B$ and no higher cohomology, being the direct image from the affine generic open $\operatorname{Spec}B$ under the affine principal open immersion. Now take the long exact sequences of the two quotient sheaves in (8). For $q>1$ shift degree by one. For $q=1$ take the cokernel of the map from $B$ into degree zero on both sides. The maps from $B$ agree by construction. This proves (5) as an isomorphism of $R$-modules.

## 4. From the comparison to finite equations

Still use $R$ in place of $S$. For a list $f$ with ideal $I$, in degree $q\ge0$ take alternating arrays with $q+1$ indices in $I^{(q+1)m}$, and differential given by the left side of (1). For $r\ge m$ the transition to level $r$ multiplies each entry by $(f_{i_0}\cdots f_{i_q})^{r-m}$. It commutes with the differentials. On the intersection of the $q+1$ charts in $Y_I$ a section has the form
$$
                 c/(f_{i_0}\cdots f_{i_q})^m,
                          \qquad c\in I^{(q+1)m}.
$$
Indeed this intersection is the affine standard open for the product of the indicated degree-one elements of the Rees ring $\bigoplus_{s\ge0}I^s$, with degree-zero localization as its ring. Two representatives agree exactly when they agree after increasing the level, even for zero divisors. At a common denominator the restriction differential is (1). The limit complex is the alternating Čech complex of the affine chart cover of the separated scheme $Y_I$, computing structure-sheaf cohomology since all intersections are affine.

By exactness of filtered colimits, every class has a representative satisfying (1) at a finite level, and vanishing is witnessed by a boundary at some higher level. Pullback to the blowup of $IJ$ uses the product chart indexed by $(i,a)$ over chart $i$. Rewriting the original fraction with product denominators at level $r$ multiplies its numerator by $\prod_k f_{i_k}^{r-m}h_{a_k}^{r}$, the factor in (2). Repeated original indices give zero by alternation. Equation (2) thus means exactly that $w$ kills the class after the allowed refinement. This yields the test with $R$ by (5).

The multiplier can equivalently be taken as $\pi^N$. Given $w\in R\cap B^\times$, one has $\pi^N w^{-1}\in R$ for $N$ large, and $\pi^N$, $N>0$, is itself a topologically nilpotent unit. All topologically nilpotent units belong to $R$. Take a maximum over the finitely many degrees.

## 5. Independence of the plus-ring

Put $S=B^\circ$. For lists in $R$ the map to the $S$-arrays is inclusion. Multiplication by $\pi$ maps back since $\pi (IS)^e\subseteq I^e$. Both maps commute with differentials and refinement by lists in $R$. Scaling a list $f$ by $\pi$ identifies its complexes with the scaled ones by multiplying degree-$q$ arrays at level $m$ by $\pi^{(q+1)m}$. This is an isomorphism because $\pi$ is regular. The same rule in the target identifies product refinements when scaling either factor, as one also sees directly in (2).

* Given a bound $\pi^N$ over $R$, take data over $S$. Scale the list $f$ by $\pi$, with the corresponding change of array. The list entries now lie in $R$. Multiply the new array once more by $\pi$ to obtain data over $R$. Apply (2) there, pass to $S$, and undo the list scaling in source and target. The result is (2) over $S$ with $w=\pi^{N+1}$.
* Conversely for data over $R$ apply the test over $S$ with $w=\pi^N$. Scale $h$ by $\pi$ with its corresponding target array scaling, so the list is in $R$. Multiply the resulting identity by $\pi$ to bring the boundary array into the required ideal power over $R$. This gives (2) with $w=\pi^{N+1}$.

Thus boundedness over any plus-ring is equivalent to the test over $S$. By (3) the latter involves only the abstract ring on each connected nonfield factor.

## 6. Reduction, connected factors and fields

Every valuation kills nilpotents, and the plus-ring contains them all. The spaces for $A$ and $A_{\rm red}$ with the image plus-ring are canonically homeomorphic with the same rational opens. The image plus-ring is open and integrally closed since a lifted monic relation that holds modulo the nilradical has a power holding upstairs. The natural map
$$
                 \mathcal O/\mathcal O^+
                   \longrightarrow
                 \mathcal O_{\rm red}/\mathcal O_{\rm red}^+
$$
is an isomorphism. Injectivity follows from the pointwise characterization of integral sections, unchanged by reduction. Surjectivity holds on stalks by approximation on a rational domain by algebraic fractions modulo integral error. Such fractions lift to the original ring. The map on global analytic functions $A\to A_{\rm red}$ is surjective. The long exact sequences and Tate acyclicity now identify positive integral cohomology on the two spaces compatibly with multiplication by $\pi$.

Every idempotent belongs to the plus-ring by integrality. The space splits into the corresponding disjoint union, and its cohomology is the finite product of the factor groups. The finitely many bounds can be combined.

A field factor in the strictly affinoid case is a finite extension of $K$, with power-bounded ring a valuation ring. The same conclusion about the power-bounded ring holds for arbitrary affinoid radii. The spectral norm is the maximum of finitely many multiplicative norms by finiteness of the Shilov boundary (alternatively pass to a strict Gauss extension and restrict the finitely many boundary seminorms). On a field distinct such norms extending the nontrivial norm on $K$ are inequivalent. By weak approximation the field is dense in the product of their completions. It is already complete for the maximum norm, so identifies with that product, forcing a single norm. In the valuation ring every admissible finitely generated ideal is principal generated by a nonzerodivisor. Its blowup is the original affine scheme. The right side of (5) therefore vanishes in all positive degrees for the maximal plus-ring, and Section 5 handles every other plus-ring. This completes the proof.

## References to standard inputs

* [Problem 39 and its comment](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_39). We use $j$ throughout for the upper degree.
* M. Temkin, [Introduction to Berkovich analytic spaces](https://arxiv.org/pdf/1010.2235), §§3.1 and 3.4, for the spectral norm, strictification by free radii, finite type reduction in the strict case and the Shilov boundary.
* S. Morel, [Adic spaces](https://web.math.princeton.edu/~smorel/adic_notes.pdf), Theorem IV.1.1.5(c), for Tate acyclicity in the strongly noetherian case, as well as the rational localization construction. Finite-variable Tate extensions of affinoids are again affinoid and noetherian.
* Stacks Project, [Cohomology and colimits, Lemma 20.19.3](https://stacks.math.columbia.edu/tag/01FE) for cohomology of limits of spectral spaces. Section 3 gives details of the special case of the formal Riemann–Zariski description needed here.
