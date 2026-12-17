# Problem 25. Testing a stationary affinoid tower

[Stable.affinoid_iff](../LocalPerfectoid/Questions/Q25/GaussStability.lean) proves the following result over every perfectoid field $K$. Let $A$ be a nonzero strict affinoid algebra and $f$ a finite $K$-algebra endomorphism. The algebra may have nilpotents and $f$ need not be injective. On the canonical reduction take the quotient by the stable kernel of the iterates. Write $D$ for this quotient and $u$ for the induced endomorphism. For each minimal prime $q$ let $L_q=\operatorname{Frac}(D/q)$ and put
$$
 N=\#\operatorname{Min}(D)\cdot\max_q \log_p[L_q:L_q^p].
$$
There exists a globally dense perfectoid affinoid tilde-limit if and only if $u^N(a)\bmod q\in L_q^p$ for all $a\in D$ and all $q$. This statement uses the full plus ring at the finite levels. [AffinoidLimit](../LocalPerfectoid/Questions/Q25/TwentyFiveAffinoid.lean) requires compatible continuous ring maps, the plus-ring inclusions, the homeomorphism onto the space of compatible adic points, and density of the union of the global images. The [local criterion](#detecting-the-global-criterion-on-local-perfectoid-charts) gives the same existence test using independently chosen perfectoid charts through the paths. The [prescribed model theorem](#global-density-on-a-prescribed-affinoid-model) gives global density on the given perfectoid affinoid model. There is also a [finite test by completed residue fields](#a-finite-test-by-completed-residue-fields).

The first two sections establish the result for injective dynamics on a reduced affinoid. The later sections remove those restrictions and treat finite extensions and the completed algebraic closure.

Let $A$ be a nonzero reduced strict affinoid over a perfectoid field $K$ of residue characteristic $p$. Let $f:A\to A$ be a finite injective $K$-algebra homomorphism. Flatness is unnecessary for the results here. Use $A^\circ$ as plus ring. Write $B$ for the separated completion of the stationary colimit with the topology given by the union of the power-bounded subrings.

## A fixed precision for all reduced strict affinoids

Choose $w\in A^\circ$ a topologically nilpotent unit fixed by $f$ with $w^p\mid p$ in $A^\circ$. Such a scalar exists over a perfectoid field. The following are equivalent.

1. There is a perfectoid affinoid tilde-limit with dense union of the images of finite-stage global sections, in the sense of [AffinoidLimit](../LocalPerfectoid/Questions/Q25/TwentyFiveAffinoid.lean).
2. $B$ is perfectoid at $p$.
3. For every $a\in A^\circ$ there are $n\ge0$ and $b\in A^\circ$ with $f^n(a)-b^p\in w^p A^\circ$.

[Stationary.lean](../LocalPerfectoid/Questions/Q25/Stationary.lean) proves the topology and spectrum assertions. A finite injective affinoid morphism on rings is a closed embedding. The [completion theorem](../LocalPerfectoid/Questions/Q18/Analytic.lean) from Problem 18 applies. It gives a uniform ring with closed embeddings of the levels, dense union and a homeomorphism of the full adic spectrum with the space of paths. Every rational open descends.

[Paths.lean](../LocalPerfectoid/Questions/Q25/Paths.lean) deals with necessity for a possibly different affinoid limit $C$ with arbitrary plus ring. Write $i_n:A\to B$ and $j_n:A\to C$ for the two systems of maps. If $j_n(a)$ is power-bounded, then $j_n(w a^m)$ is topologically nilpotent for every $m$. It belongs to $C^+$. Given any valuation on $\operatorname{Spa}(B,B^\circ)$, realize its path in $\operatorname{Spa}(C,C^+)$. The valuation of $i_n(w a^m)$ is therefore at most one. The valuative criterion for the open integrally closed subring $B^\circ$ gives $i_n(w a^m)\in B^\circ$. The powers of $i_n(a)$ lie in the bounded set $i_n(w)^{-1}B^\circ$, so $a$ is power-bounded by the closed embedding property.

We can now apply the [fixed-precision argument](../LocalPerfectoid/Questions/Q25/TwentyFiveAnalytic.lean) to either presentation. Approximate a root in the completed ring by a member of some finite level and reflect divisibility at that level. Conversely, approximate a bounded element by a bounded element at a finite level, then pull back to a level admitting the required root. In the perfectoid case stable uniformity supplies sheafiness of the canonical model. The third condition gives no uniform bound on $n$.

## A bounded test on the canonical reduction

Put $D=A^\circ/A^{\circ\circ}$ and let $\sigma$ be the endomorphism induced by $f$. For each minimal prime $q$ set
$$
   L_q=\operatorname{Frac}(D/q),\qquad
   e_q=\log_p [L_q:L_q^p],\qquad
   N=\#\operatorname{Min}(D)\cdot\max_q e_q .
$$

The following condition is necessary in the preceding theorem.
$$
  \text{For every }q\in\operatorname{Min}(D)\text{ and }a\in D,\quad
  \sigma^N(a)\bmod q\in L_q^p .
$$
It is also sufficient. We first prove this under a distinguished presentation and remove that hypothesis below. This is the only distinguished presentation property used here. The test itself refers only to $D$ and $\sigma$. The exponents allow permuted components and include $N=0$.

The proof uses Tau Ceti's finite generation and Nagata theorems for the canonical reduction. [Generic.lean](../LocalPerfectoid/Questions/Q25/Generic.lean) constructs the faithful map to $\prod L_q$ and proves finiteness of its integral closure. Injectivity of $\sigma$ follows from strictness of $f$. Choose a prime over each minimal prime under $\sigma$, then take a minimal prime inside it. The contraction is still the given minimal prime. Finiteness makes the resulting map a permutation, so the fraction maps together give an injective endomorphism of the product.

[Degree.lean](../LocalPerfectoid/Questions/Q25/Degree.lean) proves that every $[L_q:L_q^p]$ is a finite power of $p$. The extension is purely inseparable and essentially of finite type since the perfect constant field lands in $L_q^p$. The Nagata property of a field makes its integral closure finite, and here that closure is the entire field $L_q$. The [permutation theorem](../LocalPerfectoid/Questions/Q25/Permutation.lean) gives the equivalence of the displayed condition with surjectivity of Frobenius on the stationary colimit of $D$. A bounded purely inseparable height in the simultaneous normalization handles compatibility of rational roots across component intersections.

[Necessary.lean](../LocalPerfectoid/Questions/Q25/Necessary.lean) reduces the fixed-precision condition modulo topologically nilpotent elements. For the converse, [Affinoid.lean](../LocalPerfectoid/Questions/Q25/Affinoid.lean) uses a distinguished quotient. Lifting the finitely many coordinate roots gives finitely many errors of spectral seminorm strictly less than one. A common scalar $w$ can be chosen with $|w|^p$ at least all these seminorms. The quotient on power-bounded elements transfers generation modulo $w^p$ from the integral Tate algebra. Scalar Frobenius surjectivity at that precision completes the proof.

## Arbitrary finite endomorphisms

Let $A$ be a strict affinoid over a perfectoid field $K$, with the full plus ring, and let $f$ be any finite $K$-algebra endomorphism. The fixed-precision test works verbatim on the original $A^\circ$, including nilpotents and components lost under iteration. For $w$ as above, `Eventual.affinoid_iff_precision` proves
$$
  \operatorname{AffinoidLimit}(f,p)\quad\Longleftrightarrow\quad
  \forall x\in A^\circ\ \exists m\ge0,\ y\in A^\circ,\quad f^m(x)-y^p\in w^p A^\circ .
$$

For every $n$ put $J_n=(f^n)^{-1}(\sqrt{0})$ and $Q_n=A/J_n$. These ideals stabilise by noetherianity. The induced map on each $Q_n$ is finite, and injective once $J_n=J_{n+1}$. The iterate $f^n$ factors from $Q_n$ to $A_{\mathrm{red}}$. Contraction of sup seminorms shows that every representative of an integral class becomes integral after $n$ steps. Each valuation in a compatible path has support containing $J_n$. The extra plus-ring inequalities on the quotient hold by moving $n$ steps along the path. This gives a homeomorphism on all paths, including higher-rank valuations. Every map to a perfectoid limit kills $J_n$ by reducedness and compatibility. Both the plus condition and global density pass to the quotient, proving `Eventual.image_iff`. To lift divisibility by $w^p$ from the quotient, divide in $A$ first and use the same integrality observation. This gives the displayed test on $A^\circ$.

## A test intrinsic to the original special fibre

On $D=A^\circ/A^{\circ\circ}$ stabilise the kernels of the iterates of $\sigma$. Apply the bounded generic-field test above to $D/\ker(\sigma^m)$ at any stabilising $m$. This gives `Eventual.Condition`. The analytic quotient and canonical reduction need not commute for this argument. The test is necessary and sufficient. The intermediate result `Eventual.criterion_galois` allows a distinguished presentation after finite Galois extension. The final theorem removes the presentation hypothesis.

Here is the key ascent observation. If $D\to E$ is integral and equivariant, $E$ reduced Nagata of characteristic $p$, and Frobenius is onto on the stationary colimit of $D$, it is onto on the stationary colimit of $E$. Choose a monic equation of degree $d$ for $x\in E$. After a common iterate the coefficients have $p^{d+r}$-th roots for any specified $r$. In a generic field $L$ of $E$ the image of this iterate of $x$ has minimal polynomial over $L^{p^{d+r}}$ of the form $T^{p^s}-a$ with $p^s\le d$. Hence it has a $p^r$-th root in $L$. Choose $r$ one larger than the common height bound in the simultaneous normalization. The tuple of generic roots then gives a regular $p$-th root by raising to $p^{r-1}$. This proves `Eventual.integral_ascent` without assuming that either transition is injective.

For descent take the actual algebraic tensor product with the Galois field. A trace-one scalar shows that the invariants equal the original algebra in every characteristic. Work at a sufficiently late finite stage. Write $p^k$ for the $p$-part of the group order, $N=p^{k+1}$ and choose $t=w^p$ with $t^N\mid p$. Iterated approximation upstairs gives $y^N\equiv f^m(x)\bmod t^N$ for an invariant $x$. Every conjugate of $y$ agrees with $y$ modulo $t$, by integral closedness of the power-bounded subring in the ambient ring. The orbit-polynomial argument from Problem 3 gives an invariant $z\equiv y^{p^k}\bmod t$. Thus $z^p\equiv f^m(x)\bmod t$, and cancellation descends divisibility. This proof of scalar descent does not need compatibility of completed tensor products with the tower.

One sufficient condition for the bounded criterion is a distinguished presentation. The polynomial test below verifies this condition in concrete cases. Existence after finite extension and the passage from local to global density for a general rigid-space tilde-limit remain separate. The fixed-precision criterion has no presentation hypothesis.

## Finite scalar extension without a presentation hypothesis

`Eventual.perfectoid_extension` proves that every finite normed field extension $L/K$ of a perfectoid field is perfectoid. The argument works in both characteristics. For $0<\rho<1$ sufficiently close to one, choose an almost orthogonal basis $b_i$ with $|b_i|\le1$ and
$$
  \left|\sum_i a_i b_i\right|\ge\rho\max_i |a_i|.
$$
A quantitative Riesz argument gives such a basis, using the nondiscrete norm on $K$ to scale each new vector. Normalize the largest coefficient to one. Frobenius approximation on $K^\circ$ then shows that the $b_i^p$ satisfy the same bound with $\rho^p$ in place of $\rho$, provided $|p|<\rho^p$. They are therefore another basis. Choose $|\delta|=\rho$ with $|p|<\rho^{2p}$. For $x\in L^\circ$ expand $\delta^p x$ in the new basis, with integral coefficients by the bound. Approximate each coefficient by a $p$-th power modulo $p$. Dividing by $\delta^p$ gives a $p$-th power approximation to $x$ with error at most $|p|\rho^{-p}<\rho^p$, proving perfectoidness by the fixed-precision criterion.

`Eventual.bounded_test` thus requires only a finite extension and a surjective Tate presentation there lifting every element of spectral seminorm at most one to the integral ball. Independently of any such presentation, `Eventual.Scalar.finite_extension_iff` proves invariance of perfectoidness of the affinoid limit under finite Galois scalar extension.

For ascent write $G=\operatorname{Gal}(L/K)$, $d=|G|$, $R=(L\otimes_K A)^\circ$, and choose $t=w^p$ in $K^\circ$ with $w$ a pseudouniformizer and $t^{d+1}\mid p$. Every nonidentity $g\in G$ admits $u,c\in L^\circ$ such that $c(u-gu)=t$. Indeed, if $g$ acted trivially modulo $t$, induction would give triviality modulo every $t^n$. Write $x=y^p+pz$ and factor $y^p-(gy)^p$, whose geometric sum is divisible by $t$. Separation gives a contradiction.

The elements of $R$ admitting $p$-th roots modulo $t^{d+1}$ after some iterate form a subring $S$. It contains both $L^\circ$ and $R^G$ by field perfectoidness and the downstairs criterion, respectively. Starting from the constant function $F=1$ on $G$, multiply it successively by $h\mapsto c(hu-gu)$ for each nonidentity $g$. At each step $\sum_h F(h)h(x)\in S$ for every $x\in R$, initially by invariance and then by applying the preceding step to $ux$ and $x$. The resulting function is supported at the identity and has value $t^{d-1}$. Hence $t^d x\in S$ for every $x$. Given $t^d f^m(x)\equiv y^p\bmod t^{d+1}$, integral closedness gives $w^d\mid y$. Cancelling $t^d$ gives the desired congruence modulo $t$.

For an arbitrary finite extension $M/K$ use perfectness of $K$ and take a Galois closure $L$. Both $L/K$ and $L/M$ are Galois. The relative comparison uses the map $M\otimes_K A\to L\otimes_K A$ and the two canonical finite algebra topologies over $A$. Comparing both towers with the same tower over $L$ gives [Eventual.Scalar.arbitrary_extension_iff](../LocalPerfectoid/Questions/Q25/ArbitraryExtension.lean). The input $M$ needs only its algebraic field structure.

## Testing a presentation by polynomial reduction

For a strict presentation $q:T=K\langle X_1,\ldots,X_r\rangle\to A$, put
$$
  J = \operatorname{red}(T^\circ\cap\ker q)
    \subseteq \widetilde K[X_1,\ldots,X_r].
$$
Here $\operatorname{red}$ is ordinary coefficientwise reduction. If $J$ is radical, the presentation lifts every power-bounded element to an integral series. Indeed, choose a least-norm lift $y$ and a scalar $c$ with $|c|=\|y\|$. Both exist by the Tate algebra division theorem. If $|c|>1$, the image of $z=y/c$ is topologically nilpotent. The image of the open unit ball contains a neighbourhood of zero by open mapping, so some positive power of $q(z)$ has a lift of norm less than one. Then $\operatorname{red}(z)\in\sqrt{J}=J$. This means $q(z)$ itself has such a lift, contradicting minimality. This proves `Eventual.distinguished` and gives `Eventual.radical_test` after an arbitrary finite extension on any reduced iterate image.

For an integral list of equations $F_1,\ldots,F_s$ generating the kernel, one cannot in general compute $J$ by simply reducing the list. `Eventual.leading_of_regular` proves this equality when the reductions form a weakly regular sequence in the residue polynomial ring. Add an equation $F$ to the previous ideal $H$. Write $x\equiv Fy\bmod H$ for an integral element in the enlarged ideal and minimize the norm of $y$ modulo $H$. If $\|y\|=|c|>1$, reduction of $x/c-F(y/c)$ shows that $\overline F\operatorname{red}(y/c)$ belongs to the previous initial ideal. Regularity gives the same for $\operatorname{red}(y/c)$ and thus a smaller representative for $y$. Therefore $y$ is integral, proving the induction step.

In particular, `Eventual.regular_test` and `Eventual.regular_test_extension` require only the equation list of the presentation, weak regularity of its reductions and radicality of the polynomial ideal they generate. This includes singular hypersurfaces with nonzero squarefree reduction. No uniform integral lifting condition is an input to these theorems. Existence of an appropriate presentation for every reduced affinoid after a finite extension remains outside the formalization.

## A comparison over the completed algebraic closure

Let $K$ be perfectoid of residue characteristic $p$ and $C=\widehat{\overline K}$. For any strict presentation $A=K\langle X_1,\ldots,X_n\rangle/I$, define
$$
Y=\left(C\langle X_1,\ldots,X_n\rangle/(I)\right)_{\mathrm{red}}.
$$
The map $f$ extends to an endomorphism $g$ of $Y$. For $x\in Y^\circ$, write $E(m,x,y)=|g^m(x)-y^p|_{\mathrm{sup}}$. The theorem `Eventual.Geometric.closure_reduction` proves both equivalences
$$
\begin{aligned}
\operatorname{Condition}(A,f,p)&\iff
   \forall x\in Y^\circ\ \exists m,y\quad E(m,x,y)<1,\\
\operatorname{AffinoidLimit}(f,p)&\iff
   \exists\delta<1\ \forall x\in Y^\circ\ \exists m,y\quad E(m,x,y)\le\delta.
\end{aligned}
$$
The root $y$ lies in $Y$, and is automatically integral under either inequality. These comparisons do not require either presentation to be distinguished. The construction uses the actual quotient by the extended ideal and its nilradical. The finite stages $L\otimes_K A$ for finite $K\subseteq L\subseteq C$ have dense union in $Y$. Their maps preserve the spectral seminorm. Contractivity follows from integral equations with controlled coefficients, and the reverse bound from extending every geometric character of $A$ to $Y$.

Descent requires an estimate independent of $[L:K]$. After a finite Galois enlargement, for any $v\in K$ with $0<|v|<1$ and $|p|\le |v|^{2p}$ there exists an integral scalar $c$ with trace $v$. To prove this, choose a scalar $t$ sufficiently close to the unit sphere so that $|v|\le|t|^{|G|-1}$. Interpolate on the Galois group by multiplying the constant function one by factors $h\mapsto a(hu-gu)$ for each $g\ne 1$, with $a,u$ integral and $a(u-gu)=t$. The resulting sum is $t^{|G|-1}$ and the ultrametric inequality bounds it by the absolute value of a single integral trace. Rescaling gives $c$.

If an invariant integral element $x$ has an approximate root $y$ upstairs with $|x-y^p|_{\mathrm{sup}}\le |v|^{2p}$, every conjugate of $y$ agrees with it modulo $v^2$. Thus $\sum_g g(cy)$ differs from $vy$ by a multiple of $v^2$, and division by $v$ gives an invariant integral element agreeing with $y$ modulo $v$. Its $p$-th power approximates $x$ with error at most $|v|^p$. This proves `Eventual.Scalar.reflect_finite` and permits approximation of a single root over $C$ by one at any sufficiently accurate finite stage.

The theorem `Eventual.Geometric.closure_test` therefore suffices with a distinguished presentation only of $Y$ over $C$. The proof below supplies integral lifts using Gauss stability in mixed characteristic. In equal characteristic we use power coordinates directly.

**Mathematical conclusion using a published theorem.** The distinguished-presentation theorem of Bosch–Güntzer–Remmert, §6.4.3, applies to every reduced strict affinoid over an algebraically closed complete field. See the statement and integral lifting argument immediately before and in [Proposition 2.2 of *Non-Archimedean normal families*](https://aif.centre-mersenne.org/item/10.5802/aif.3432.pdf#page=10). The algebra $Y$ satisfies precisely these hypotheses. Choose the resulting surjection with quotient norm equal to the supremum norm on $Y$. Every coset has a least-norm representative, so integral elements lift to integral series. Consequently the bounded test is sufficient for every nonzero strict affinoid and every finite endomorphism in this setting. The Lean theorem `Geometric.criterion_of_algebraically_closed` proves this implication from the classical theorem in its quotient-norm formulation. It does not itself formalize the classical theorem.

## A finite coordinate test for every strict presentation

Fix any surjective presentation $\pi:K\langle X_i:i\in I\rangle\to A$, with $I$ finite, and write $R=A^\circ$. The affinoid can be nonreduced. One can choose $N\ge0$ and a scalar $d$ with $|p|<|d|<1$, before choosing the finite self-map $f$. Define
$$
  W_0=R,\qquad W_{r+1}=\{a^p+db:a,b\in W_r\}.
$$
Then the tower has a perfectoid affinoid limit exactly when
$$
  \exists m\ge0\quad\forall i\in I,\qquad
  f^m(\pi(X_i))\in W_{N+1}.
$$
For any chosen iterate this is a finite system of polynomial equations with integral unknowns. Each successful iterate already gives $f^m(x)\in R^p+dR$ for every $x\in R$. The depth is independent of the map. The theorem does not bound the iterate $m$ and is distinct from the bounded generic-field test on the canonical reduction.

The key point is that dividing by one scalar costs one level. Every $W_r$ contains the integral constants by field perfectoidness. It is a subring by induction since $W_{r+1}$ is the preimage of the Frobenius image of $W_r/dW_r$. Also $d^r R\subseteq W_r$. Suppose $e\mid d$ is a scalar having a $p^{r+1}$-st root in the ground field. If $ex=a^p+db$ lies in $W_{r+1}$ with $a,b\in W_r$, write $e=c^p$. Integral closedness gives $a=ca'$ with $a'\in R$. For $r>0$ the induction hypothesis gives $a'\in W_{r-1}$. Hence $x=(a')^p+(d/e)b\in W_r$, as claimed.

To choose the parameters, fix a norm $\rho$ of a scalar with $|p|<\rho<1$. Open mapping onto the reduced quotient and equivalence of its Banach and spectral norms give $N$ such that elements of spectral norm at most $\rho^N$ in the reduced quotient lift integrally. Choose $d=t^{p^{N+1}}$ of norm $\rho$ using successive approximate scalar roots, which are exact on absolute values above $|p|$. Thus each $d^Nx$ lifts integrally up to a nilpotent error, divisible in $R$ by $d^{N+1}$. Under the coordinate test the image of every integral Tate series lies in $W_{N+1}$ after the chosen iterate, by polynomial approximation modulo $d^{N+1}$. Dividing $N$ times now gives the ordinary precision criterion. Conversely, given that criterion, apply it recursively to the approximate root and the normalized error. Finitely many successful iterates can be replaced by their maximum since the subrings are invariant under the self-map.

The Lean theorems are Eventual.finite_coordinate_test and Eventual.uniform_precision, using Digits.divide_step, Digits.finite_test and Digits.parameters.

## The bounded test from a nonreduced model

Let $q:T=K\langle X_1,\dots,X_n\rangle\twoheadrightarrow A$ be any strict presentation and $J$ its polynomial initial ideal. Use the original bounded criterion $\operatorname{Condition}(A,f,p)$. Suppose some positive iterate $f^k$ has integral lifts $t_i\in T^\circ$ on these coordinates, meaning $q(t_i)=f^k q(X_i)$. Write $u$ for polynomial substitution by their reductions. A sufficient extra hypothesis for equivalence of the bounded criterion with perfectoidness is
$$u(\sqrt J)\subseteq J.$$
Thus the special fibre may have nilpotents. In particular, when the reductions of a list of defining relations form a weakly regular sequence, use the ideal generated by that list of reductions. These are the results `Eventual.Formal.polynomial_test` and `Eventual.Formal.regular_test`. Existence of such a lift for some model and iterate in full generality is still open in this formalisation.

Here is the argument. Set $S=q(T^\circ)$. The condition says that every element of $S$ with zero canonical reduction is taken by $f^k$ into $q(T^{\circ\circ})$. Indeed an integral series has topologically nilpotent image exactly when its reduction belongs to $\sqrt J$, by open mapping, and has image in $q(T^{\circ\circ})$ exactly when its reduction belongs to $J$. This condition alone implies $f^k(S)\subseteq S$. If some $f^k x$ for $x\in S$ has a minimal lift of norm $|c|>1$, apply the condition to $x/c$ and multiply by $c$ to contradict minimality.

Write $D$ for the canonical reduction and $C$ for the image of $S$ in $D$. The map on canonical reductions is finite by Grauert–Remmert. The $C$-submodules $\{z\in D:z^{p^e}\in C\}$ therefore stabilise at some $e$. In particular any element of $C$ with a $p^{e+1}$-st root in $D$ has a $p$-th root in $C$. Under the bounded criterion a common multiple $m$ of $k$ makes each $f^m q(X_i)$ such an element modulo topologically nilpotent elements. Lift its root in $S$, subtract the $p$-th power, and apply $f^k$. The result is a simultaneous factorisation
$$f^{m+k}q(X_i)=q(y_i)^p+q(z_i),\qquad y_i,z_i\in T^\circ,\quad \|z_i\|<1.$$

Such a factorisation already suffices, independently of how it is obtained. Choose $d,N$ as in the recursive digit test, taking $|d|$ large enough that each $z_i\in dT^\circ$. Every iteration of the factorisation gains one level of the test on all of $S$. More precisely if $f^{j(m+k)}S\subseteq W_j$, then $f^{(j+1)(m+k)}q(X_i)\in W_{j+1}$ for each $i$. Since $W_{j+1}$ is a subring containing constants and $d^{j+1}A^\circ$, polynomial approximation takes care of all of $S$. Taking $j+1=N+1$ and applying the division argument gives the result. This is `Eventual.Digits.of_formal_step`.

When a lift is supplied for $f$ itself, one can check the extra hypothesis by a terminating sequence of polynomial ideal computations. Put $L_j=(u^j)^{-1}J$. The equivariant lift gives $u(J)\subseteq J$, so $L_j$ increases and stabilises by Noetherianity. Stop at the first $L_j=L_{j+1}$. Then $\sqrt J\subseteq L_j$ if and only if some positive iterate kills the nilpotent special-fibre directions. This is `Eventual.Formal.stopping`. Failure of the inclusion only means that this model does not supply the hypothesis.

The coordinate lift and polynomial substitution condition can instead be checked after any finite scalar extension on the reduced image of any iterate. The conclusion still concerns the original canonical reduction and the original tower. This is `Eventual.Formal.polynomial_extension`, using finite ascent of the special-fibre test, invariance of perfectoid limits under scalar extension and the affinoid norm comparison.

## Computing the field test on the polynomial model

One can eliminate the canonical reduction from the actual computation. For any invariant presentation, put $P=\widetilde K[X_1,\dots,X_n]$, $D=P/\sqrt J$ and $E=A^\circ/A^{\circ\circ}$. There is an injective finite ring map $D\to E$. Indeed the kernel of $P\to E$ is precisely $\sqrt J$, by the open mapping argument for topologically nilpotent elements. Finiteness follows by factoring the finite map on canonical reductions from the presenting Tate algebra. The endomorphism of $D$ is given by the supplied polynomial substitution.

Surjectivity of Frobenius on the stationary colimits is equivalent for these two rings. Ascent is `Eventual.integral_ascent`. For descent choose the height bound $e$ for $D\subseteq E$. A given element of $D$ acquires a $p^{e+1}$-st root in $E$ after some iterate. The $p^e$-th power of that root then belongs to $D$. Thus the bounded test on the original canonical reduction is equivalent to the same bounded test on the reduced polynomial quotient, even if the substitution fails to kill the nilradical. This is `Eventual.Formal.generic_iff`.

Both the test and the existence of a perfectoid affinoid limit are invariant under replacing $f$ by any positive iterate. For the latter, use the same finite coordinate test for both maps. A successful iterate remains successful at any later level, hence at some multiple of the chosen power.

In particular `Eventual.Formal.polynomial_only_extension` uses a presentation of the reduced image of any iterate after any finite scalar extension. Supply integral coordinate lifts of a positive power and compute the polynomial substitution $u$ on reduction. Once the increasing chain $L_j=(u^j)^{-1}J$ stabilises, check $\sqrt J\subseteq L_j$. If it holds, the tower has a perfectoid affinoid limit exactly when the bounded generic-field test succeeds for $u$ on $P/\sqrt J$. All the special-fibre tests now use only $J$ and $u$. The presenting model must still pass the displayed containment test.

## Equal characteristic via power coordinates

[Eventual.EqualChar.affinoid_iff](../LocalPerfectoid/Questions/Q25/EqualChar.lean) proves the bounded generic-field criterion for any finite endomorphism of a nonzero strict affinoid algebra over a perfectoid field of characteristic $p$. The test is `Eventual.Condition` on the original canonical reduction. No reducedness, injectivity or distinguished-presentation hypothesis is required.

The argument is independent of the distinguished-presentation theorem. Fix a strict affinoid domain $A$ over a complete nontrivially valued perfectoid field $K$ of characteristic $p$, and a finite injective endomorphism $f$. Put $D=A^\circ/A^{\circ\circ}$ and write $s$ for the spectral norm. Assume the bounded condition holds on $D$.

Choose $q=p^e$ sufficiently high so that every $x\in A$ which is a $q$-th power in its fraction field is already a $p$-th power in $A$. This follows from finiteness of the normalization and stabilization of the ascending $A$-submodules of the normalization consisting of elements whose $p^j$-th power lies in $A$. The argument works for reduced affinoids using the total quotient ring. For any fixed regular denominator $h$, small error in $h^q x - z^q$ guarantees small error in $x-y^p$ for a suitable $y\in A$. Indeed the map
$$ A\oplus A\longrightarrow A,\quad (a,b)\longmapsto h^q a-b^q $$
is linear over $A$ acting by its $e$-fold Frobenius on the target and on the first summand, and by the ordinary action on the second summand. Frobenius is finite since this is true on a presenting Tate algebra by variable expansion and perfectness of $K$. Hence the map is strict by finite module theory over complete Noetherian Tate rings. Subtract a small pair with the specified error, then use the choice of $q$.

Take a finite injective Noether normalization $B=K\langle X_1,\ldots,X_d\rangle\to A$. Each minimal prime of $D$ contracts to zero in the reduction of $B$. Indeed nonzero classes of the latter are regular in $D$, by the multiplicativity of the spectral norm against scalars from $B$. Thus each component field of $D$ has degree $q^d$ over its subfield of $q$-th powers. This degree is invariant under finite field extension by the tower formula and commutation of Frobenius. The corresponding degree for $\operatorname{Frac} A$ is also $q^d$, since Gauss decomposition on $B$ has basis the monomials of individual exponents below $q$ over $B^q$.

Choose $1,t_1,\ldots,t_{q^d-1}$ integral with reductions simultaneously forming such a basis at each generic point. To do this first choose a basis containing one in each component field. Clear denominators in the nonconstant coordinates by $q$-th powers and multiply these coordinates by the $q$-th power of an element vanishing on all other components but not on the chosen one. Now sum over components.

The lifts are orthogonal, in the precise sense
$$s(a^q+\textstyle\sum_i y_i^q t_i)=\max(s(a)^q,\max_i s(y_i)^q).$$
If the right side is positive, let $x$ be a coefficient of largest norm. There is a positive $m$ such that $s(x)^m=|c|$ for some scalar $c$. Multiplying every coefficient by $x^{m-1}/c$ preserves integrality after normalization and brings $x$ to norm one. A strict inequality would give a nontrivial relation on the special fibre. This argument avoids any assumption of divisibility on the value group. The same normalization shows that multiplication by an element with regular reduction is isometric.

By the degree calculation the lifts form a basis over $\operatorname{Frac}(A)^q$. Since $A$ is finite over $A^q$, clear denominators on a finite generating set. A single denominator $h$ can be taken from $B$, since $A$ is finite over $B$. Scale to Gauss norm one. Every $x\in A$ then has a representation
$$ h^q x=a^q+\sum_i y_i^q t_i.$$
The reductions of $h$ and every $f^m h$ are regular, since the injective map on $D$ permutes the minimal primes.

By the bounded condition, at a common iterate $\psi=f^m$ one has $s(\psi t_i-w_i^q)\leq\eta<1$. If all $s(y_i)^q\leq\delta$, then $s((\psi h)^q\psi x-b^q)\leq\delta\eta$ for $b=\psi a+\sum_i \psi(y_i)w_i$. Write $h^q\psi x=c^q+\sum_i z_i^q t_i$. Multiply the error estimate by $h^q$ and apply orthogonality to the coefficients $(\psi h)c-hb$ and $(\psi h)z_i$. Since $\psi h$ acts isometrically, all $s(z_i)^q\leq\delta\eta$. Iterating gives a uniform estimate $s(h^q\psi^j x-a_j^q)\leq\eta^j$ for all $s(x)\leq1$. Approximate cancellation now gives uniform Frobenius approximation and hence the perfectoid affinoid limit.

For a reduced affinoid and an injective finite map, replace the map by a positive iterate fixing all minimal primes. The bounded condition is invariant under this change and ascends to each component $A_i$ by integrality. Choose $q$ as above for $A$. Apply the domain argument on each component to obtain arbitrarily small errors for $q$-th roots. One can iterate the $p$-th root approximation by additivity of Frobenius. The estimates continue to hold at every later stage, so choose a common iterate.

To return to the original algebra, for each minimal prime choose $s_i$ outside it and inside every other minimal prime. Then $h=\sum_i s_i$ is regular, and $h\prod_i A_i\subset A$ by lifting each coordinate and multiplying by $s_i$. If the componentwise errors $f^m(x)_i-z_i^q$ are bounded by $\epsilon$, take $y\in A$ with components $h_i z_i$. The spectral norm is the maximum of the spectral norms on the components. Hence
$$s(h^q f^m(x)-y^q)\le s(h^q)\epsilon.$$
Approximate cancellation once again gives arbitrary precision on $A$. This proves `Eventual.EqualChar.reduced_uniform`, with a single iterate working for the entire power-bounded subring. Finally `Eventual.of_image` passes through a reduced image after the kernels have stabilized, giving the criterion on the original ring. For the general comparison with local density see [the affinoid colimit](#affinoid-density-in-the-tilde-limit) and the [intrinsic criterion](#allowing-the-parameter-to-appear-later).

## The bounded test from stability of the Gauss fraction fields

The proof in [Eventual.Stable.criterion_of_gauss](../LocalPerfectoid/Questions/Q25/GaussRank.lean) reduces the mixed-characteristic bounded criterion to the following field statement. Take $C=\widehat{\bar K}$ and let $F$ be the fraction field of any unit polydisc over $C$, with its Gauss norm. Every finite field extension $L/F$ has an orthonormal $F$-basis for the spectral norm, even when that norm is not multiplicative.

This is the classical stability input of Grauert, Remmert and Gruson (BGR §§3.6 and 5.3.2/1, also applied by [Berkovich](https://www.wisdom.weizmann.ac.il/~vova/Inven_1994_115_formal.pdf#page=14)). In characteristic zero one can pass through the completion of $F$. Separability makes $L\otimes_F\widehat F$ a product of finite field extensions. The maximum of their norms restricts to the spectral norm. Stability gives orthogonal bases on each factor, and the value group is divisible, so these can be made orthonormal. Approximating each basis vector by an element of $L$ with error strictly below one preserves the orthonormal estimates. [GaussFactors](../LocalPerfectoid/Questions/Q25/GaussFactors.lean) proves the norm comparison. Every conjugate of an element of $L$ is killed by the minimal polynomial of some component, since the product of the component polynomials kills the element in the tensor product. The opposite inequality follows from the root bound for the original minimal polynomial. [GaussDescent](../LocalPerfectoid/Questions/Q25/GaussDescent.lean) proves this descent for any dense isometric extension to a complete ultrametric field and any finite separable extension of the source. The proof of stability over the completion follows below.

Here is the formalized passage to affinoids. Write $T=C\langle X_1,\ldots,X_n\rangle$. For a finite injection $T\to A$ into a strict affinoid domain, the spectral norm on $L=\operatorname{Frac}A$ restricts to the affinoid supremum seminorm on $A$. The minimal polynomial formula gives this equality on both sides. Multiply each orthonormal basis vector by a scalar of norm one in $F$ so that it belongs to $A$. This is possible because $A$ is finite over $T$ and nonzero elements of $T$ have norms in $|C^\times|$. The reductions are linearly independent over $\widetilde T$. This proves the rank inequality used by `Stable.criterion_of_ranks`.

Conversely, the rank inequality suffices for the integral calculation. Suppose a family of length $m$ in $\widetilde A$ is linearly independent over $\widetilde T$ and no family of length $m+1$ in $A$ is linearly independent over $T$. Lift the family integrally to $v_i$. For coefficients in $T$, the spectral norm of $\sum_i a_i v_i$ is $\max_i\|a_i\|$ by scaling to the unit ball and reducing. Hence the lifts are independent. Apply the length bound to each extra vector in a finite generating set and multiply the resulting denominators. This gives $b\ne0$ in $T$ with $b A\subseteq\sum_i T v_i$. Scale $b$ to norm one. Its reduction is regular in $\widetilde A$ by torsion-freeness of the reduction, so multiplication by $b$ is isometric.

The submodule of $T^m$ consisting of $a$ with $\sum_i a_i v_i\in bA$ therefore maps to $A$ by dividing by $b$, and maps its Gauss unit ball onto $A^\circ$. The strict generating theorem for submodules of finite free Tate modules now gives finitely many generators of $A^\circ$ over $T^\circ$.

For a nonzero reduced algebra, choose any surjection from a Tate algebra $U$. On each minimal-prime quotient, Noether normalization can be chosen to factor through $U$ by a contractive map $T\to U$. Thus the integral algebra on each component has finitely many generators over $U^\circ$. On the product of the component rings, use the combined family and take the inverse image of the original algebra in the corresponding free $U$-module. The spectral norm is the maximum of the norms on the components, so the inverse image again has the required surjectivity on unit balls. Strict generators applied a second time prove integral finiteness on the original algebra. Adjoining a Tate variable for each of these generators gives a presentation lifting the entire spectral unit ball integrally. The previous geometric comparison then applies.

### The coefficient equations for a Gauss field

Two ingredients of the mixed-characteristic argument hold quite generally.
Let $K$ be algebraically closed, $p\ge 2$ an integer and $D,R_j,M_{ij}$
polynomials in a finite list of variables. There exist polynomials $W_i$
such that for every multi-index $\nu$ one has
$$
([T^\nu]W_i)^p=[T^{p\nu}]\sum_j D^{p-2}M_{ij}(R_j-pW_j).
$$
To see this, take a common total degree bound $N$ for the data and
restrict $W_i$ to total degree at most $N$. The right side before
coefficient extraction has degree at most $pN$. Hence only the coefficients
up to degree $N$ give equations. They take the form
$w_i^p=b_i+\sum_j a_{ij}w_j$ after indexing by pairs.

The polynomials $Z_i=X_i^p-\sum_j a_{ij}X_j$ define a finite map.
The monomials with individual exponents below $p$ span $K[X]$ over $K[Z]$,
since replacing $X_i^p$ by $Z_i+\sum_j a_{ij}X_j$ decreases the total
degree in the $X$ variables. Transcendence degree gives algebraic
independence of the $Z_i$. Evaluation at $b$ on $K[Z]$ extends across
the integral inclusion to $K[X]$ because $K$ is algebraically closed.
See [Solve](../LocalPerfectoid/Questions/Q25/Solve.lean) and
[SolvePoly](../LocalPerfectoid/Questions/Q25/SolvePoly.lean).

[MatrixLeft](../LocalPerfectoid/Questions/Q25/MatrixLeft.lean) proves
that a linear isometry of finite sup-norm spaces over an ultrametric field
has a left inverse of norm at most one. Choose a unit entry of the first
unit vector $e$, obtaining a contractive functional $u$ with $u(e)=1$.
Subtract $u(x)e$ from every remaining vector $x$. The new family is still
orthonormal since the correction changes only the coefficient of $e$.
Extend the corrected row of prescribed values by induction and compose
with the projection $x\mapsto x-u(x)e$ before restoring the first value.
This works without completeness. We now use both lemmas in the degree-$p$ argument.

### Reduction to a single prime degree extension

Let $F$ be a complete ultrametric extension of an algebraically closed scalar field $C$ of characteristic zero with the same norm values and with $|p| < 1$. The theorem [KummerStep.orthonormal](../LocalPerfectoid/Questions/Q25/SylowStep.lean) reduces existence of orthonormal bases in all finite extensions of F to the following assertion. If $E/F$ has an orthonormal basis and $L/E$ has degree $p$, generated by a norm-one element with $p$-th power in $E$, there is a norm-one $w$ in $L$ with $|w-x|\ge1$ for all $x\in E$.

First, the trace is contractive by the next coefficient of the minimal polynomial. All norm values of finite extensions still occur in C, by the constant coefficient formula. If the extension degree is prime to p, append the inverse of a norm-one trace annihilator of a given partial orthonormal family. Multiplication by the annihilator followed by trace recovers the new coordinate up to the degree, a unit. Thus the new family remains orthonormal.

In a degree p extension L/E, if a unit w is separated from E, then w is separated from every element α of degree d < p over E. Indeed its minimal polynomial is unchanged over L by coprimality of d and p. Thus the normalized trace of α from L(α) to L is in E, and the normalized trace is contractive. Factoring any polynomial of degree less than p into linear terms now shows that its value at w dominates every coefficient in norm. This gives the orthonormal power basis, without a separate defect or ramification theorem.

An orthonormal basis descends to subextensions by contracting dual coordinates. Every vector has a norm-attaining contractive functional obtained from an ambient coordinate. Append a normalized vector in the common kernel of previously constructed dual coordinates and correct its norm-attaining functional to annihilate the old vectors. Orthonormal bases compose in towers by products. Thus one can pass to a finite Galois closure. The fixed field of a Sylow p-subgroup has prime-to-p degree. Above it choose successive normal subgroups of index p. Each cyclic extension of degree p is Kummer, and its generator can be normalized using C. This proves the reduction, leaving precisely the separating-unit assertion for these extensions.

The remaining separating-unit input for completed unit-radius Gauss fields follows from Kummer.Gauss.solver and Kummer.witness. The theorem kummerStep_of_solver supplies scalar norms from the algebraically closed constants without adjoining any new field. The matrix-to-functional conversion is Kummer.dual. Each dual row acts by a bounded matrix of multipliers whose entries are sums of pure coefficients times inverse monomials. After projection away from mixed terms, the monomial extraction identities turn the row action into the original matrix product, hence recover each input coordinate. The assembled theorem gauss_stable includes descent to the incomplete fraction field.

## An orthonormal basis for a cyclic extension at a Gauss valuation

Let $C$ be a complete algebraically closed nonarchimedean field with $0<|p|=P<1$ for a prime $p$. Write $G=C(T_1,\ldots,T_n)$ with its Gauss norm, $F=\widehat G$, and $H=C(T_1^p,\ldots,T_n^p)$. The completion of the fraction field of the Tate algebra is also $F$, since polynomials are dense in the Tate algebra. Assume a finite extension $E/F$ has an orthonormal basis $e_i$. We show that every degree-$p$ extension $L=E(z)$ with $z^p\in E$ has an orthonormal basis over $E$. We may scale $z$ to norm one by divisibility of the value group of $C$ and the norm formula for finite extensions.

### Distance

Put $d=\inf_{x\in E}|z-x|$. Completeness gives $d>0$. We claim the minimum is attained. Suppose otherwise, so $d<1$. Choose $x$ with $\alpha=|z-x|$ arbitrarily close to $d$ from above and $\alpha<1$, so $|x|=1$. Put $t=z/x-1$ and $r=(1+t)^p-1\in E$. Then $|t|=\alpha$ and $d$ is still its unattained distance to $E$. The binomial theorem gives
$$|r-t^p-pt|\le P\alpha^2.$$
If $d^{p-1}<P$, take $x$ close enough that $\max(\alpha^p/P,\alpha^2)<d$. Then $r/p$ is too close to $t$. Hence $d^{p-1}\ge P$. Take $x$ close enough that $P\alpha^2<d^p$ and fix it. Now $|r|\le\alpha^p$ and $\epsilon=P\alpha^p \le P\alpha^2<d^p$.

We will find $b\in E$ of norm at most $\alpha$ such that for every $a\in E$ with $|a|\le\alpha$,
$$|a-b|^p\le\max(\epsilon,|r-p b-a^p|).\tag{1}$$
This is the projected equation in `Kummer.Solver`.

### The pure and mixed terms

Call a monomial pure if all exponents are divisible by $p$. A mixed rational function is a polynomial having no pure terms divided by a nonzero polynomial having only pure terms. Mixed functions form an $H$-vector space $V$. The disjoint supports imply $|x|\le |x+y|$ for $x\in H$, $y\in V$, by clearing denominators. For $\nu,\mu\in\{0,\ldots,p-1\}^n$, $T^{-\nu}T^\mu$ is mixed when $\nu\ne\mu$, as seen by clearing $T^{p\nu}$.

For $f=\sum a_u T^u$ put $\Gamma(f)=\sum a_u^p T^{p u}$. Then
$$|f^p-\Gamma(f)|\le P|f|^p,\qquad |\Gamma(f)|=|f|^p.$$
In mixed characteristic $f^p$ need not belong to $H$. The relative error bound is preserved by products and quotients. It follows that each $c\in H$ is within $P|c|$ of the $p$-th power of an element of $G$, by taking roots of scalar coefficients in a pure numerator and denominator. Conversely each $v\in F$ has $v^p$ within $P|v|^p$ of an element of $H$, by density and the same estimate. Moreover every $v\in F$ of norm at most one can be approximated with error $P$ by $\sum_\nu c_\nu T^\nu$, $c_\nu\in H$, $|c_\nu|\le1$. Indeed approximate $v$ by $f/D$ with $|D|=1$, replace this fraction by $fD^{p-1}/\Gamma(D)$, then group monomials by residue classes. These are `Kummer.Pure`, `Kummer.Gauss.root`, `purePow`, and `split`.

### A matrix of multipliers

Identify $E$ with $F^m$ via $e_i$. Approximate the coordinates of $e_k^p$ by vectors $u_k$ of the form $u_{kj}=\sum_\nu A_{k,j\nu}T^\nu$ as above. The columns of $A$ indexed by $k$ are orthonormal over $H$. For $x_k\in H$ choose $a_k\in G$ with $|x_k-a_k^p|\le P|x_k|$. Then
$$\left\|\sum_k x_k u_k-\left(\sum_k a_k e_k\right)^p\right\|\le P\max_k|x_k|.$$
This proves orthonormality since $|a_k|^p=|x_k|$. More generally the displayed estimate holds for any choice of approximants $a_k\in F$ satisfying those inequalities.

Integral unit-pivot elimination gives a contractive left inverse $B$ for these columns. Set $M_{ij}=\sum_\nu B_{i,j\nu}T^{-\nu}$. Then $|M_{ij}|\le1$ and, for all $x\in H^m$,
$$\sum_j M_{ij}\sum_k x_k u_{kj} - x_i\in V.\tag{2}$$
This follows by separating the equal-exponent terms. The Lean lemmas are `Kummer.sum_coords`, `orthogonal`, `matrix_left`, and `Kummer.dual`.

### A finite system over the constants

Find a common polynomial denominator $D$ of norm one and polynomials $N_{ij}$ and $R_j$ with $|D M_{ij}-N_{ij}|,|D r_j-R_j|\le\epsilon$. Choose $N$ bounding the degrees of all these polynomials. Write $W_j$ for unknown polynomials of degree at most $N$. Impose
$$[T^\nu](W_i)\,^{\!p}=[T^{p\nu}]Y_i,\qquad
Y_i=\sum_j D^{p-2}N_{ij}(R_j-pW_j),\qquad |\nu|\le N,$$
where the left side is the $p$-th power of the coefficient. These equations are affine-linear in the unknowns on the right. More generally the map $w\mapsto(w_i^p-\sum_j M_{ij}'w_j)_i$ is finite, since the monomials with individual exponents less than $p$ span by degree descent. Its components are algebraically independent by dimension, so every fibre over $C$ has a $C$-point. The equations therefore have a solution. Degree $\le pN$ of $Y_i$ ensures $Y_i-\Gamma(W_i)$ has no pure terms. Coefficient norms give $\|W\|^p\le\max(\alpha^p,P\|W\|)$, so $\|W\|\le\alpha$ because $P\le\alpha^{p-1}$.

Put $b_i=W_i/D$, $q=\Gamma(D)\in H$. The choice of approximants and the bound $|q-D^p|\le P$ give
$$\left|q\sum_j M_{ij}(r_j-pb_j)-Y_i\right|\le\epsilon,\qquad
|q b_i^p-\Gamma(W_i)|\le\epsilon.$$
Divide by $q$, of norm one, to find $z_i=(Y_i-\Gamma(W_i))/q\in V$ with
$$\left|\sum_j M_{ij}(r_j-pb_j)-b_i^p-z_i\right|\le\epsilon.\tag{3}$$
The Lean lemmas are `solve_poly`, `Kummer.Gauss.solve`, and `Kummer.Gauss.system`.

### Detection

Identify $b$ with $\sum b_i e_i$. Fix $a=\sum a_i e_i$ of norm at most $\alpha$. Choose $x_i,y_i\in H$ with errors at most $P|a_i|^p,P|b_i|^p$ against $a_i^p,b_i^p$ respectively. Put $\delta=\max(\epsilon,|r-p b-a^p|)$. The column estimate gives $\|\sum x_i u_i-a^p\|\le\epsilon$. Subtract (3) from (2) to obtain an element of $x_i-y_i+V$ with norm at most $\delta$. Disjoint supports give $|x_i-y_i|\le\delta$. Thus $|a_i^p-b_i^p|\le\delta$, and the binomial estimate gives $|a_i-b_i|^p\le\delta$. This proves (1), formalised in [Kummer.Gauss.solver](../LocalPerfectoid/Questions/Q25/KummerSolver.lean).

Now $R=|t-b|>d$ by nonattainment. Choose $a\in E$ with $\rho=|t-a|<R$. Then $|a-b|=R$ and $|a|\le\alpha$. Yet
$$|r-p b-a^p|\le\max(P\alpha^2,PR,\rho^p,P\alpha^p)<R^p,$$
contradicting (1). The minimum is attained by [Kummer.attain](../LocalPerfectoid/Questions/Q25/KummerAttain.lean).

Subtract the minimizer and normalize by a scalar to obtain a unit $w\in L$ with $|w-x|\ge1$ for all $x\in E$. This remains true for every algebraic $x$ of degree less than $p$ over $E$ by averaging its conjugates, since their number is prime to $p$ and $[L:E]=p$. Factoring polynomials of degree less than $p$ now shows $1,w,\ldots,w^{p-1}$ is an orthonormal basis. These are `Kummer.witness`, `trace_far`, and `unitBasis_of_far`.

[GaussField](../LocalPerfectoid/Questions/Q25/GaussField.lean) verifies the coefficient norms, density with denominators of norm one, and equality of norm values with the scalar field. This completes [gauss_stable](../LocalPerfectoid/Questions/Q25/GaussStability.lean) for algebraically closed nontrivially normed ultrametric fields of characteristic zero with $|p|<1$. The proof of the field theorem itself allows incomplete constants. Applying it over the completed algebraic closure and using the equal-characteristic argument gives the claimed equivalence for strict affinoids.

## Detecting the global criterion on local perfectoid charts

Fix a finite endomorphism $f$ of a nonzero strict affinoid $A$ over a perfectoid field. Write $D=A^\circ/A^{\circ\circ}$ and let $\sigma$ denote the induced endomorphism of $D$. A path means a compatible sequence of points of $\operatorname{Spa}(A,A^\circ)$.

The local hypothesis in `LocallyDense` only asks that each path be realized at a point of some perfectoid affinoid chart with compatible maps from the tower. On that chart the pullbacks of sections from finite-stage opens containing the image of the chart must be dense in the complete ring of the chart. The opens are arbitrary, the chart may depend on the path, and its plus ring may be any ring of integral elements. Even the compatibility of different charts on overlaps is unnecessary. Thus this hypothesis follows from a perfectoid tilde-limit with the usual local density on affinoid charts. The conclusion is the existence of a globally dense perfectoid affinoid model. For a prescribed uniform sheafy affinoid model, the [comparison below](#global-density-on-a-prescribed-affinoid-model) gives the isomorphism as well. The passage from a general rigid-space atlas remains separate.

The intermediate property `PathPowers` asks that for every path $x$, $a\in A^\circ$ and $m\ge0$ there are $n\ge0$ and $u,v\in A$ with
$$
  |f^n(a)v^{p^m}-u^{p^m}|_{x_n}<|v^{p^m}|_{x_n}.
$$
This includes the condition $|v|_{x_n}>0$. It also implies $|u|_{x_n}\le |v|_{x_n}$.

For necessity, lift $x$ to a chart point $y$. In the perfectoid ring of the chart take an approximate $p^m$-th root of the image of $a$ modulo $p$. The error is topologically nilpotent and has value strictly below one at $y$. Since this is an open condition, replace the root by a pullback from some finite-stage open. Choose a rational neighbourhood of $x_n$ in that open, and inside its inverse image a rational neighbourhood of $y$. The pullback of the restricted section agrees with the restricted pullback by naturality. The valuation of $y$ extends continuously to the completed rational localization of the chart. Fractions of global functions are dense on the finite-stage rational neighbourhood, so one such fraction still satisfies the strict inequality. Clearing its denominator gives `PathPowers`. This proves `LocallyDense.path_powers`, without a rank-one hypothesis and without imposing global density.

For the converse assume first that $A$ is reduced and $f$ injective. The key is a uniform bound $N$, depending only on $A$, with the following property. If $x\in\operatorname{Spa}(A,A^\circ)$ specializes to a minimal prime $q$ of $D$, then for any $N+1$ elements $t_0,\ldots,t_N$ of $A$ there exist $c_i\in A^\circ$ with
$$
   \sum_{i=0}^N c_i t_i\in\operatorname{supp}(x),
   \qquad \bar c_i\notin q\quad\text{for some }i .
$$
To prove it choose a minimal prime $P$ of $A$ contained in the support. Choose a finite injective normalization $T\to A/P$ by a unit Tate algebra, factoring through $A$. The rank of $A/P$ over $T$ bounds the length of an independent family. Normalize a dependence by a scalar so the largest coefficient norm is one. Each coefficient now lifts to $A^\circ$ through the chosen map. At least one is a unit-norm element of $T$. Its image in the canonical reduction of $A/P$ is regular by torsion-freeness over the reduction of $T$. Its lift avoids $q$. Indeed, some $s\notin q$ annihilates $q$ since $D$ is reduced with finitely many minimal primes. If the lift belonged to $q$, regularity would kill $s$ in the reduction of $A/P$. But the kernel of this reduction map is contained in $q$, by continuity of the induced valuation on $A/P$. Take the maximum over the finitely many $P$ to obtain `rank_bound`.

Apply this bound to $t_i=u^iv^{N-i}$ with $m=N+1$. In the residue field of the valuation ring of $x$ write $b$ for the residue of $u/v$. It satisfies $b^{p^{N+1}}=\bar a$ and a nontrivial equation $\sum \bar c_i b^i=0$ over $L_q=\operatorname{Frac}(D/q)$, where here $a$ denotes the element at the level of $x$. Raising the equation to $p^{N+1}$ shows $\bar a$ satisfies an equation of degree at most $N$ over $L_q^{p^{N+1}}$. Its purely inseparable degree is therefore $p^r$ with $r\le N$, so $\bar a$ is a $p$-th power in $L_q$. This argument is `fraction_root`, using `root_of_relation` and `deep_root`.

Take a path over each initial generic point, with generic specialization at every stage. The power approximation along that path gives an eventual $p$-th root in the corresponding generic field. The permutation of generic points synchronizes the times and finite simultaneous normalization gives the condition on the stationary colimit of $D$. This is `of_path_powers`. Passing to the reduced stabilized image handles arbitrary finite endomorphisms.

## A finite test by completed residue fields

`ResiduePath` proves necessity of the finite-level path condition from perfectoid completed residue fields. Let v be an arbitrary point of Spa(B,B°). Any quotient in the residue field can be approximated by quotients of any dense subset of B, with denominator outside the support, by continuity at a nonzero denominator. The same approximation holds in the completed residue field H by density. When H is perfectoid, iterate Frobenius surjectivity modulo p on H° to extract a pᵐ-th root up to pH°. Every element of pH° is topologically nilpotent, and the subset of roots with topologically nilpotent error is open. Choose an approximant there. Topological nilpotence implies strict valuation less than one even in higher rank. Clearing denominators and transporting both elements to a common stage gives `residue_approx`. The canonical compatible-path homeomorphism yields `pathPowers_of_residues`.

`PerfectResidue` proves `perfectoid_residue` for any complete Hausdorff perfectoid Tate ring B and any v as above, using `DenseFractions`. The valuation subring of H is bounded. Multiplication by one pseudo-uniformizer sends H° into this subring, so H is uniform. Fractions of the continuous image of B are dense in H. For a power-bounded fraction, adjoin this ratio and a sufficiently small power of the pseudo-uniformizer divided by its denominator on a rational chart, which is perfectoid. Push down a root modulo p, and use density for general elements of H°. Neither implication replaces the valuation by its rank-one coarsening.

`RankOne` and `LiftRank` reduce to rank one. A continuous valuation on a Tate ring admits a nontrivial rank-one vertical generization in the same adic spectrum, by microbiality. Any strict inequality there descends to the original valuation since weak inequalities are preserved by coarsening with equal support. Thus `pathPowers_of_rank_one` holds, and `lift_generic_rank_one` realizes each generic point of the canonical reduction along any topological embedding of Tate rings. Indeed, take an arbitrary lift and pass to a rank-one generization. The specialized prime can only shrink, and a contracted minimal prime cannot shrink strictly.

For the finite test, let $A$ first be reduced with $f$ injective and take the canonical completion $B$ as above. For each minimal prime $q$ of the canonical reduction of $A$, choose a point $v_q$ of $\operatorname{Spa}(B,B^\circ)$ specializing to $q$ under the initial projection. Such lifts exist even with rank one. Indeed the initial map $A\to B$ is a topological embedding, so it reflects topological nilpotence and induces an injection of canonical reductions. Lift a minimal prime along this injection, then lift the resulting prime to an adic point. Passing to a rank-one vertical generization only shrinks the contracted prime, which was already minimal.

For **every** such choice, $B$ is perfectoid if and only if all the completed residue fields $\mathcal H(v_q)$ are perfectoid. The forward implication works at every point. Conversely apply the fraction approximation just on the chosen paths. Their later centers are still minimal by incomparability for the integral reduction endomorphism. Thus the preceding degree bound and generic-field argument apply. These are [generic_family and finite_residues_iff](../LocalPerfectoid/Questions/Q25/FiniteResidues.lean). This uses stationarity and finiteness of the endomorphism. The general tower implication fails in [Problem 21](../LocalPerfectoid/Questions/Q21/Solution.lean).

For arbitrary finite dynamics use the same construction for $A/J_n$ at any $n$ with $J_n=J_{n+1}$. The [residue-field criterion](../LocalPerfectoid/Questions/Q25/ResidueCriterion.lean) on this completion is equivalent to the bounded test on the original stabilized canonical reduction. The [local and global existence criteria](../LocalPerfectoid/Questions/Q25/LocalCriterion.lean) are formulated on the original tower.

## Global density on a prescribed affinoid model

Let $A$ be a nonzero strict affinoid over a perfectoid field and $f$ a finite self-map. Fix a complete Hausdorff uniform Tate ring $B$, an arbitrary ring of integral elements $S$, and a compatible family $v_i:A\to B$ of continuous pair maps inducing a homeomorphism from $\operatorname{Spa}(B,S)$ to the space of compatible paths. Suppose the rational structure presheaf of $(B,S)$ is a sheaf for every presentation. Use the following local approximation hypothesis.

* For each $y\in\operatorname{Spa}(B,S)$ and $b\in B$, there is an open neighbourhood $U$ of $y$ such that $b|_U$ is in the closure of pullbacks of sections from finite-stage opens containing the projected image of $U$. The neighbourhood may depend on $b$ and the finite-stage opens may vary with the approximants.

Then $B$ is perfectoid if and only if the reduction criterion holds. If $B$ is perfectoid, this local approximation condition is equivalent to global density of $\bigcup_i v_i(A)$ in this very same $B$. These are [Model.perfectoid_iff and Model.local_iff_dense](../LocalPerfectoid/Questions/Q25/ModelCriterion.lean).

For necessity, take the approximate power root on $B$ as in the pathwise argument. Shrink the open of approximation to a rational neighbourhood and approximate the required power of the root modulo topologically nilpotent elements. This condition is open and survives all subsequent restrictions. Restriction to rational neighbourhoods in both source and target and fractional approximation on the finite-stage rational neighbourhood now give the pathwise test.

For sufficiency, choose a globally dense perfectoid model $C$ from the reduction criterion. Form the closure of the joint image of the stages in $C\times B$. The points of the two spectra correspond, so integrality on the $C$-side of a finite-stage element implies integrality on the $B$-side. This implication survives closure because both plus rings are open and closed. Thus the inverse image of the plus ring of $C$ in the graph is bounded. A pseudo-uniformizer from the bottom stage now shows that projection to $C$ is a closed embedding, hence bijective by density. This constructs the continuous comparison $\theta:C\to B$ preserving plus rings and inducing the prescribed homeomorphism.

On every rational open $V$ in the spectrum of $C$, the map of sections to its inverse image is a closed embedding. Test this first on the dense fractions. Integrality of such a fraction in either rational localization amounts to a comparison of the numerator and denominator at the corresponding points. Surjectivity on points reflects these comparisons. The integral lattices are open and closed, so integrality is reflected on all sections. The source lattice is bounded by stable uniformity of $C$, proving the closed embedding.

For $b\in B$ and any point choose a rational $V$ as above whose inverse image is contained in the neighbourhood of approximation. Each approximant restricts to a pullback of a section over $V$, by composition and naturality of the rational structure presheaf maps. Closedness gives an actual local lift of $b$. Injectivity on pairwise intersections and sheafiness glue the lifts to a global $c\in C$ with $\theta(c)=b$. The global map reflects integrality by surjectivity on points, and the same boundedness argument shows its inverse is continuous. Hence $B$ and $C$ are isomorphic as Huber pairs compatibly with the stage maps ([Model.comparison](../LocalPerfectoid/Questions/Q25/ModelCone.lean)).

The same prescribed uniform affinoid model is perfectoid if and only if its completed residue fields at all rank-one points are perfectoid. Equivalently, one may test the completed residue fields at all points. This holds with the arbitrary plus ring and local approximation hypothesis above. The results are [Model.rank_iff and Model.residues_iff](../LocalPerfectoid/Questions/Q25/ModelResidue.lean).

In fact `Model.dense_levels` proves that the union of finite-stage residue fields has dense image in each completed residue field of the model, at arbitrary rank. For a scalar $b$ and any fixed point $y$, first approximate a scalar restriction by an actual pullback modulo topologically nilpotent elements on a rational neighbourhood. Shrinking further around $y$ gives an approximation by a finite-stage fraction with error of value strictly below one at $y$. Apply this to $b$ divided by large powers of a pseudo-uniformizer from the bottom stage. The valuation subring of the completed residue field is bounded, so multiplying back gives approximations to arbitrary precision. The closure of the finite-stage fraction field now contains the image of $B$, hence also all residue fractions. Those are dense.

If rank-one residues are perfectoid, pass at each point to a rank-one vertical generization. Approximate a deep power root in its completed residue field by a fraction from one finite stage. The resulting strict inequality descends to the original point. This gives the pathwise power test, and the prescribed model theorem applies. The converse uses the perfectoidness of a complete uniform Tate ring containing dense fractions of a perfectoid ring, applied to the completed residue field.

## A prescribed limit need not be assumed affinoid

Fix a nonzero strict affinoid algebra A over a perfectoid field, a finite
endomorphism f and a sheafy pre-adic space X. Let e identify the underlying
topological space of X with the compatible paths. Write aᵢ for the given
pullbacks A → Γ(X, O). On an open chart w from Spa(B,S), the stage maps vᵢ
must give the components of e ∘ w on points, recover w* aᵢ on sections and
commute with the tower. The subring S can be any ring of integral elements.

The theorem `perfect_atlas_affinoid` assumes an open cover by perfectoid
affinoid charts on which pullbacks from arbitrary finite-stage open
neighbourhoods of the chart image are dense. It proves that X itself is
isomorphic as a pre-adic space to a perfectoid affinoid and that the aᵢ
have jointly dense image in Γ(X, O). Thus the conclusion concerns the
specified space and pullbacks. The bounded test on the stabilized
canonical reduction holds. More generally `atlas_iff` identifies existence
of such a cover on X with the bounded test together with a uniform
sheafy atlas on X admitting local approximations of the scalar sections,
as in `UniformAtlas`. This allows the uniform charts to be different from
the perfectoid charts.

To see the comparison, first obtain a dense perfectoid model Spa(C,R)
by the local criterion on paths. For each uniform chart the closure of
the joint graph gives a continuous map C → B. It respects plus rings
by testing on compatible paths. On points the resulting map identifies
Spa(B,S) with the corresponding open of Spa(C,R). It remains to check
analytic sections, since identifying the points alone does not suffice.

On a rational V contained in this open the pullback of sections is
a closed embedding. The valuative proof only needs surjectivity onto V.
Local approximations of a scalar b of B thus lift to actual sections over
a rational cover of V. The lifts agree by injectivity on intersections
and glue on V. If V has denominator s, its preimage has denominator
the image of s. Fractions with numerator a scalar b of B and a power
of that denominator are dense. They all lift because s already becomes
a unit on V. The pullback is consequently a topological isomorphism on
the rational basis. The basis criterion for sheaves now proves that the
actual morphism of pre-adic spaces is an open immersion.

On overlaps the morphisms agree by density of the stage images in C
and agreement on their pullbacks. The chart immersions into X and into
Spa(C,R) are both jointly surjective. The reverse overlap compatibility
follows by lifting through one immersion and cancelling its counterpart.
Gluing produces inverse pre-adic morphisms. The resulting isomorphism
commutes with the given path homeomorphisms and the global pullbacks.
The general comparison `comparison_of_atlas` works for any dense stably
uniform model. It does not require stationarity beyond the notation for
the stage maps and compatibility.

This proves the global comparison for arbitrary covered limit spaces of
a stationary affinoid tower. The finite levels here are still affinoid.
General finite endomorphisms of arbitrary rigid spaces are separate.

## Periodic affinoid covers

The files InvariantPaths, PathCone, ReturnMaps, ReturnCriterion and PeriodicAtlas
extend the model comparison to genuine nonaffinoid dynamics admitting a
cover by completely invariant affinoid opens for positive iterates.
No single period or common exponent is required. For instance the two
standard closed discs on the projective line are each preserved in both
directions under a positive power map, so a common invariant affinoid
domain for the whole space need not be available.

Fix an adic endomorphism F of X and a sheafy adic cone T with level maps
Y → X and the homeomorphism to compatible paths. On a chart j with
positive return time m and finite strict affinoid return map σ, complete
invariance means that F^{-m}(j) = j, with compatibility as morphisms in
the forward direction. Sampling at multiples of m is a homeomorphism of
path spaces. From a sampled path, its entry at i is determined by applying
F^{m n - i} to entry n of the sampled path for any m n ≥ i. Therefore the
inverse image of j at level zero has exactly the path space of σ.
The sampled level morphisms lift uniquely through the open immersion j.
This proves the actual restricted cone comparison, including compatibility
on section rings via the fully faithful functor on sheafy affinoids.

For each such preimage we impose local approximation on uniform charts.
The pullbacks used here are induced by the actual level morphisms and
the approximants may be sections on arbitrary opens of the finite stages.
Theorem ReturnChart.criterion says that the preimage admits tilde-limit
density on a perfectoid chart cover precisely when it has local uniform
chart approximation and the bounded reduction test for σ succeeds.
In this case the entire preimage is perfectoid affinoid, with joint density
on global sections. Theorem periodic gives an actual perfectoid adic space
in the sense of Question 26 when the charts cover X. The statement applies
to a prescribed cone, without assuming a global presentation of Y or a
global affine model of X. It does not construct the cone for arbitrary
endomorphisms of rigid spaces.

### Perfectoidness of the actual space

RationalEvaluation, PerfectOpen and PerfectPeriodic strengthen the test to
an equivalence for perfectoidness of the space itself. There is no need to
assume density on perfectoid charts, or even that uniform approximable
charts are perfectoid.

The key observation is that any point on a complete sheafy Tate affinoid
open in a perfectoid space has perfectoid completed residue field. To see
this, take such an open Spa(B,B⁺), and choose a perfectoid chart containing
the point. Shrink the perfectoid chart rationally around the point inside
Spa(B,B⁺), getting Spa(D,D⁺), then shrink Spa(B,B⁺) rationally inside
Spa(D,D⁺), getting Spa(E,E⁺). The first shrink preserves perfectoidness.
The second admits a continuous evaluation E → H into the completed
residue field H computed in B, including for points of higher rank.
The actual analytic maps B → D → E → H compose to the given evaluation.
Fractions of B have dense image in H, so fractions of D also have dense
image. This implies that H is perfectoid by the dense-fractions lemma.
In particular the proof requires no assertion that B itself is perfectoid,
which would be problematic in view of Problem 2.

Applying the local scalar approximation theorem in the uniform charts
gives pathwise power approximation whenever the space is perfectoid.
Thus space_iff treats an arbitrary sheafy uniform atlas for a finite
strict-affinoid dynamical tower. Theorem periodic_perfectoid_iff treats
an arbitrary sheafy cone with periodic completely invariant affinoid
cover and local scalar approximation over the corresponding preimages.
The two statements use the actual Question 26 predicate IsPerfectoidSpace.
When this holds the preimages are all perfectoid affinoid with jointly
dense level maps, by ReturnChart.global_of_perfectoid.

### Density on the original ambient adic tower

The remaining chart-density hypotheses can be stated entirely in terms
of the given cone of morphisms into X. For a morphism g : Z → X let
imageSections g be the set of sections on Z pulled back from some open
V of X containing g(Z). For a chart w of the proposed limit Y, take the
union over n of these sets for g = w followed by level n. PerfectCover
and StableCover ask for a covering by complete sheafy affinoid open
immersions, perfectoid or stably uniform respectively, with these unions
dense in global analytic sections. The opens on X need not be affinoid.
No compatibility of those charts with a return cover on X is required.

Density propagates to sufficiently small charts. The union is closed under
multiplication, by going to a common level and intersecting opens. A member
which is a unit on the receiving chart has its inverse in the union as
well. Indeed the stalk maps are local, so the image of the chart lies
in the unit locus of the presenting section. Restrict to this locus and
take the inverse there. This is where sheafiness on X enters. In a complete
uniform Tate ring the closure of such a set retains both properties.
For inversion, approximate a unit a by b from the set so that e = 1-b/a
is small and topologically nilpotent. Then b is invertible and its inverse
is a⁻¹ times the geometric sum of powers of e. The sum is power bounded.
Uniformity makes the error a⁻¹ e times this sum uniformly small.

On a rational subchart, fractions of scalars of the larger chart are
dense. The previous argument thus transports density through rational
refinement of a stably uniform chart. Refinement can place each chart
inside the inverse image of any specified return domain. At that point,
every finite-stage pullback also comes from a sampled stage, by passing
to any multiple of the return time at least as large as the given index
and pulling the presenting section along the intervening iterates.
This proves the earlier local approximation hypothesis directly.

Theorem stable_tilde_iff now detects perfectoidness of the prescribed
sheafy cone with StableCover, by the bounded tests for a covering family
of periodic completely invariant return domains of X. Theorem
tilde_cover_iff gives the exact equivalence between PerfectCover and
StableCover together with those tests. In the converse direction the
entire inverse images of the return domains are perfectoid affinoid,
and their jointly dense scalar pullbacks come from actual opens of X.
The results concern a prescribed model. Construction of the model and
dynamics without such return domains are separate issues.

## Arbitrary dynamics on a prescribed sheafy cone

### Automatic density on a perfectoid basis

Suppose a sheafy adic cone is a tilde-limit in the sense that it has the
path homeomorphism and some covering by complete sheafy Tate charts with
density of pullbacks from arbitrary finite-stage opens. The covering
charts can be nonuniform. Theorem perfect_basis shows that perfectoidness
of the ambient space automatically gives a basis of perfectoid affinoids
with the same density. This statement applies to arbitrary self-maps of
sheafy pre-adic spaces, without assumptions on finite generation,
periodicity or the existence of completely invariant opens.

Around a point, let Z be an original chart with density and choose
a perfectoid chart through the same point. Shrink the perfectoid chart
rationally to D inside Z and inside a prescribed neighbourhood. Shrink Z
rationally to E inside D. Finally shrink D rationally to V inside E.
In this diagram V ⊆ E ⊆ D ⊆ Z both D and V are perfectoid. Work in the
closure of the finite-stage images on V. It contains the restrictions of
all sections on Z by continuity. It therefore contains the restrictions
of all sections on E, since E is rational in Z and the closure on V is
closed under inversion of units. In particular it contains the restrictions
of sections on D. Apply the same argument to the rational pair V ⊆ D
to prove density on V. No inversion statement on E or Z is needed.

Theorem perfect_cover_iff compares the bare tilde-limit condition and
perfectoidness with tilde-limit density on a perfectoid cover.
Theorem tilde_necessary proves that on any such perfectoid tilde-limit
every strict finite return chart passes its bounded test and its preimage
is perfectoid affinoid with joint density. This necessity does not assume
a covering by return charts. If there is a covering, tilde_space_iff gives
an exact equivalence with the existence of a stably uniform tilde-limit
cover and all the bounded return tests.

### Rank-one comparisons on a dense set

Write D for the pullbacks from opens at finite levels in a complete
sheafy Tate chart B. Assume D is dense. Its elements of rank-one absolute
value at most one everywhere include D ∩ B°. Boundedness of the former
set forces uniformity, since B° is open and closed and the latter set
is dense in B°. Now the rank-one condition characterizes membership in
B°. One may take a pseudo-uniformizer v in D by approximating a given
parameter u modulo u²B°. The new parameter differs from u by a unit
factor in B°. For the prime p require the comparisons
|p| ≤ |v|ᵖ and, for each rank-one bounded a in D, the existence of a
rank-one bounded b in D with |a − bᵖ| ≤ |v|ᵖ everywhere at rank one.
These are divisibilities in B° by vᵖ. Since the ideal vᵖB° is open,
density gives the same lifting statement on all of B° and permits
choosing the representatives of the roots from D. See rank_iff and
tilde_power_iff.

### Pathwise test at finite levels

Let F act on a sheafy pre-adic space X and let M be any set of inverse
paths. A stage for M consists of an index i and an open U of X containing
the projection of M at i. One can move k levels forward and shrink inside
the preimage of U by the k-th iterate, always retaining the corresponding
projection of M. The section maps are genuine pullback and restriction.
Every finite family of finite-level values on a limit chart admits one
common stage. More precisely, a prescribed stage can be refined until any
additional finite-level value is represented there.

For sections at one stage write C(v,a,b) when, at each projected point of
M and for every n ≥ 0, we have |v aⁿ| ≤ |bⁿ| in the stalk valuation on X.
The predicate PathTest(F,M,p) asks for a stage and a section v satisfying
0 < |v| < 1 and C(v,p,vᵖ). On every refinement and for every section a
satisfying C(v,a,1), some further refinement must carry a section b with
C(v,b,1) and C(v,a−bᵖ,vᵖ). Here each letter denotes its pullback to the
stage on which the comparison is made. All of this uses X alone.

For an open immersion of a complete Hausdorff sheafy Tate affinoid
Spa(B,B⁺) into an adic cone with the path homeomorphism, let M be the
set of paths through its image. Assume finite-level values D are dense.
Then the chart is perfectoid at p if and only if PathTest(F,M,p) holds
and the values of those finite-stage sections satisfying |a| ≤ 1 on M
form a bounded subset of B.

Indeed, the indicated subset is precisely D ∩ B⁺. Its boundedness
implies boundedness of B⁺ by density and openness. A pseudo-uniformizer
multiplies B° into B⁺, giving uniformity without an initial uniformity
assumption. Conversely uniformity gives this boundedness at once.
The pointwise inequalities for v characterize pseudo-uniformizers,
and C(v,a,b) for invertible b then characterizes a/b ∈ B°. In one
direction v(a/b)ⁿ lies in B⁺ for all n by topological nilpotence.
Conversely these inclusions bound all powers by v⁻¹B⁺. The extra
multiplier matters for higher-rank valuations when B⁺ is smaller than B°.
Using the finite-level parameter and congruence criterion for the dense
set D now proves the equivalence. The resulting space statement is
tilde_path_iff, or space_path_iff for a given tilde-limit. Neither
periodicity nor stable uniformity is assumed.

The path test is intrinsic to X, F and the indicated paths. The
boundedness clause still refers to the topology on the chart in the
cone, and the space statement presupposes a sheafy cone.

## Constructing the global tilde-limit from independent charts

### Independence from the global cone

The chart version only requires a compatible family of morphisms from
a complete Hausdorff uniform Tate affinoid into X and density of finite
stage sections in global sections of that affinoid. It requires no global
cone, and even allows a noninjective path map u for this test. The proof
uses directedness of the stages over range(u), taking intersections of
the two pulled-back opens at the sum of the indices. The same inequalities
in the stalk valuations of X then give the equivalence

    PathTest F (Set.range u) p ↔ IsPerfectoidTateRing p B.

The two sides are related by lone_path_iff. Hence on charts with open
path embeddings one can replace perfectoidness by uniformity together
with the intrinsic power test. The formal equivalence of the two local
cover criteria is uniform_local_paths_iff.

The uniform path chart hypothesis no longer requires even sheafiness.
For a complete Hausdorff uniform Tate pair the pre-adic presentation
and its global sections already support the test. The implication to
perfectoidness gives stable uniformity, hence sheafiness for every
presentation. No incidence hypothesis involving a single affinoid
containing every stage image is used.

### The joint graph

Suppose two complete uniform charts C and B carry compatible maps
to X at all levels, with the image of B contained in the image of C at
each level. Assume density on C. Form the subring of C × B consisting of
pairs represented by a single section over an open of X containing the
two images at some level. To combine two representatives, pull both to
the later of their levels, then intersect the opens. The first projection
has dense image. Whenever the first coordinate belongs to C⁺, the second
belongs to B⁺. Indeed every point of Spa(B,B⁺) shares its projection
at the chosen level with some point of Spa(C,C⁺). The comparison of
the germ with 1 is the same at these points.

Approximation modulo the square of a pseudo-uniformizer in C° gives a
representative whose first coordinate is a topologically nilpotent unit.
Shrink its representing open to the invertibility locus. This retains
both images by inclusion and puts the inverse pair in the subring.
The second coordinate is topologically nilpotent by the same comparison
of stalk valuations, now with strict inequality at all points.
This proves joint_parameter.

Pass to the closure of the joint ring. The implication between plus rings
persists since C⁺ is open and B⁺ closed. Thus the inverse image of C⁺
under the first projection is bounded by uniformity on both sides. Scaling
by the joint unit proves that this projection is a topological embedding.
Completeness closes its image, so density makes it an isomorphism.
The other projection now defines a continuous ring map respecting the
plus rings and all the common representatives. This gives weak_lift.
The stagewise inclusion hypothesis here does not require the same
matching point to work at all levels.

### Lifting on overlaps without a global affinoid neighbourhood at any finite stage

The target chart of the lift is a perfectoid affinoid with stage maps L and a path map u that is an open embedding. Pullbacks of sections defined near entire stage images of L have dense union. The source chart is another perfectoid affinoid with compatible maps M and a continuous path map v. The maps u and v take values in the path space of the ambient tower. A point of the source whose path is in the target path image has a neighbourhood mapping to the target over every finite level. This is `ScottishTwentyFive.Eventual.Rigid.overlap_general`.

First shrink the source rationally inside the preimage of the open target path image. This enforces image containment at every level at once. The joint ring construction gives a map k preserving pullbacks of all sections defined near entire target stage images. That is `SharesSections`. The induced map on global sections determines an actual map into the target affinoid. Conversely, equality on a dense family of global sections determines maps into any affinoid from any sheafy source. This uses continuity, separatedness of the section ring and Tau Ceti's `presentationLimitAppTop_injective`. In particular `TildeCover.unique` gives uniqueness of a lift into any such tilde-limit from a sheafy source.

To pass from the identity on finite-stage sections to equality of the underlying morphisms, fix one level n and one point x of the source. Choose a matching point y in the target and an ambient affinoid open around its image at n. Refine the target rationally near y so its image at n lies inside this open. The refinement is uniform and retains density by approximating with fractions. Refine the source inside the inverse image of this smaller target path chart. The joint ring construction supplies a new map between refinements. Composing this map into the original target gives k restricted to the smaller source by equality on the original dense sections. On the refinements, the entire images at n now lie inside one affinoid open. Equality on sections from that open proves equality of the two morphisms at n. These comparisons cover the source. This is `maps_levels`, which uses only an affinoid atlas of the ambient space. The level and point may be chosen afresh at each application.

### Gluing adic charts over the path space

The theorem `ScottishTwentyFive.Eventual.Rigid.glue_paths` starts with
sheafy pre-adic charts carrying compatible maps to every level of the
tower. Their maps on points must be open embeddings covering the space
of compatible paths. Given points in different charts on the same path,
one needs a local map of pre-adic spaces from an open neighbourhood in
the first chart to the second over every level. Such maps must be unique
on every open subspace.

The overlap in the first chart is the inverse image of the path image of
the second. The lifts glue on this entire open by Tau Ceti's theorem on
gluing morphisms. To check agreement on an intersection, identify its
open immersion into the first chart with the restriction to its image.
Equality at every level gives equality of the underlying paths. This
places the map in the reverse overlap and defines a transition.

On three charts we rotate the pullback describing the triple overlap,
using the same equality of paths to factor both projections. Three
rotations in succession preserve every level and hence give the
identity by uniqueness on the triple overlap. Tau Ceti's gluing theorem
now constructs a sheafy pre-adic space. The level maps descend through
the multicoequalizer. Points represent the same path precisely when
identified by an overlap, and the path map is open by the chartwise open
embedding hypothesis. This proves the required homeomorphism. The glued
space is adic if and only if all the charts are adic.

### Local existence and the universal property

Let $F$ be any endomorphism of an analytic adic space $X$. The theorem
`analytic_tilde_iff` gives an existence test on the space of sequences
$F(x_{n+1})=x_n$. Each sequence must belong to the open image of an
affinoid perfectoid chart mapping to $X$ compatibly at every level.
Its point map to the sequence space must be an embedding, and the union
of the images of sections on finite-level opens must be dense in its
affinoid ring. The charts can be chosen independently. No overlaps,
ambient limit space, periodicity or invariant affine cover are required.
The test still asks for the individual charts.

For necessity, refine the given dense cover to a basis of perfectoid
charts. Conversely, on any overlap the dense-target lifting theorem
provides local maps preserving every level. The density condition makes
these maps unique on restrictions. The gluing argument yields a single
perfectoid tilde-limit retaining the given charts (`realize_charts`).
In particular, existence of one such chart through each path gives a
basis of such charts. The theorem `affine_charts_iff` identifies the
covering hypothesis used in this proof with Tau Ceti's analyticity
predicate on adic spaces.

Theorem `perfect_tilde_universal` proves that every compatible family
of maps from a perfectoid space $Z$ to the stages factors uniquely
through this tilde-limit. Cover $Z$ by arbitrary perfectoid affinoid
opens. Their maps to paths are continuous. This suffices on the source
side of the lifting theorem, so maps exist locally into dense perfectoid
target charts. Morphisms to the tilde-limit agree if they agree at
all levels, by local density. This glues the maps over $Z$ and implies
uniqueness of the tilde-limit up to unique isomorphism over all levels
(`perfect_tilde_unique`).

### Detection on a prescribed model

For an analytic adic base the sheafy tilde-limit is unique up to unique
isomorphism among models possessing a basis of uniform affinoids on
which the finite-level pullbacks are dense. More generally,
`UniformBasis.universal` represents compatible maps from any sheafy
test space with a basis of uniform affinoids. Choose any continuous
point lift, forced by the path homeomorphism. Into a target chart,
first lift finite-stage sections on a small source chart. To check all
the level maps, shrink the target into the inverse image of one affine
open at the chosen level. Then shrink the source to match the smaller
path range. The old and new maps agree on their common target by
density. The new map pulls back all sections of the affine open
correctly, proving the required equality of morphisms.

The stably uniform cover of a model need not be the one on which
density was assumed. Inside the given dense chart take a rational open
$E$ small enough to lie in a stably uniform chart $D$. Take a rational
open $V$ of $D$ contained in $E$. Its sections admit dense fractions
from $E$ since they admit dense fractions even from $D$. Apply
`nested_dense` with the identity of $E$ as the middle inclusion.
This constructs a basis of uniform charts with density
(`StableOpens.basis`).

Consequently perfectoidness on any such prescribed sheafy model is
equivalent to existence of a perfectoid tilde-limit, or to the local
path chart criterion. The implication from existence transports the
perfectoid cover along the unique comparison isomorphism. These
statements require no invariant affinoid cover of the base.

## A criterion on the original space

[The finite-stage criterion](../LocalPerfectoid/Questions/Q25/FiniteDynamics.lean) applies to every finite endomorphism $F$ of a locally noetherian analytic adic space $X$ over a perfectoid field. For each compatible path one must find a level and an open $V$ about the corresponding point with affinoid inverse images $V_i=F^{-i}V$ satisfying the following test. Write $(A_i,A_i^+)$ for their complete Tate pairs and $\sigma_{ij}$ for pullback. Choose a pseudo-uniformizer $v$ of $A_0$ with $p\in v^p A_0^+$. Every $a\in A_i^+$ must satisfy, for some $j\ge i$ and $b\in A_j^+$,

$$
\sigma_{ij}(a)-b^p\in\sigma_{0j}(v)^p A_j^+ .
$$

This characterizes existence of a perfectoid tilde-limit. For quasicompact $X$ the path condition is equivalent to the existence of **one finite cover of $X$** by such $V$. The stage $j$ may depend on $i$ and $a$. The equivalence uses neither a model at infinity nor surjectivity or flatness of $F$. Lean proves [the affinoid inverse image theorem](../LocalPerfectoid/Questions/Q25/StrongFinite.lean) from Tau Ceti's target-local definition of finiteness, including the finite map on complete Huber pairs. Compare [Zavyalov, Theorem B.2.18](https://arxiv.org/pdf/2102.02762#page=47). The [iteration](../LocalPerfectoid/Questions/Q25/StrongTower.lean) constructs the full towers. The criterion also holds for [more general maps](../LocalPerfectoid/Questions/Q25/FieldWindows.lean) whenever such an affinoid inverse-image cover is available. The perfectoid tilde-limit is universal for perfectoid sources. For a prescribed sheafy tilde-limit admitting a stably uniform affinoid cover, the same criterion detects perfectoidness of that model.

## Towers of full inverse images

Fix an endomorphism F and complete sheafy Tate affinoid open immersions
jₙ with image Uₙ and Uₙ₊₁ = F⁻¹(Uₙ). No injectivity of the ring maps,
constancy of the stage rings or surjectivity of F is used.

* VaryingOpens recovers each transition homomorphism by factoring
  jₙ₊₁ followed by F through the open immersion jₙ, then applying the
  affinoid morphism theorem. Only Uₙ₊₁ ⊆ F⁻¹(Uₙ) is used for these maps.
  Nat.leRec extends them to all pairs of indices with the directed
  system equations, continuity and preservation of the plus rings.
* VaryingCompletion identifies the adic spectrum of the completed
  direct limit with the inverse limit of the stage spectra. The proof
  uses Tau Ceti's direct-limit theorem on the possibly non-Hausdorff
  algebraic limit, then invariance of the adic spectrum under completion.
  The comparisons preserve the original plus constraints at every rank.
* VaryingPaths and VaryingOpen identify the image on point paths
  with the open cylinder cut out by U₀. The inclusion F⁻¹(Uₙ) ⊆ Uₙ₊₁
  ensures every path in the cylinder lifts at every stage. The inverse
  is continuous coordinatewise by the open embeddings.
* VaryingChart supplies compatible actual pre-adic morphisms out of
  this affinoid whenever the completed pair is sheafy. Pullbacks of
  finite-level sections from X are dense in its global sections.
  The top-section isomorphisms identify the natural maps from
  the stage rings with pullback and every section on an open immersion
  comes from the corresponding open of X. In particular perfectoidness
  of the completed ring supplies sheafiness and an open path chart.

## Cofinality at finite stages

An open W containing all nth path coordinates of the initial cylinder
already contains the projection of some later finite stage. Otherwise
for every k take zₖ with Fⁿ⁺ᵏ(zₖ) in U₀ and Fᵏ(zₖ) outside W. This gives
a compatible prefix up to level n+k with nth coordinate outside W. In
the product of all constructible topologies the latter condition is
closed. So are all one-step compatibility conditions, since all maps
of Tate pairs are spectral and the constructible topologies are
Hausdorff. The prefixes extend to arbitrary points of the product
beyond their final level. Compactness yields an infinite compatible
path missing W at level n, a contradiction. Cofinal proves this
for spectral maps in general and AffineCofinal applies it to the
analytic maps recovered above. AffineOpen and AffineTower turn the
single assumption that affinoid opens have affinoid preimage into the
iterated tower of such opens.

## Parameters

In a perfectoid Tate ring take compatible roots πₙ with π₀ᵖ dividing p
in the power-bounded subring, say p = π₀ᵖ c. Then v = π₁ is a
pseudo-uniformizer and p = vᵖ d for d = c $\pi_0^{p-1}$. Because p ≥ 2,
d is topologically nilpotent and belongs to every plus ring. Pulling
back this relation along any affinoid open of a space over this
perfectoid base gives HasParameters, with no requirement that the
endomorphism respect the base map. Parameters treats an arbitrary
complete Hausdorff perfectoid Tate base and specializes to any
perfectoid field.

## Compact path spaces

For a quasi-compact X with an analytic affinoid cover and affinoid
pullbacks, choose finitely many complete sheafy affinoid opens covering
X. The cylinder cut out by each at level zero is homeomorphic to the
adic spectrum of its completed tower by open_paths, regardless of the
sheafiness of that completion. Thus the path space is a finite union
of quasi-compact subspaces. No quasi-separatedness or surjectivity is
needed. See PathsCompact.

TowerCover sharpens this argument. It suffices that X has some
open cover on which every iterated inverse image, including the zeroth,
is affinoid. Quasi-compactness selects finitely many members and their
compact path cylinders cover the path space.

### Rational cylinders and density on inverse-image towers

A neighbourhood of a path in the product topology contains a cylinder
imposing a single open condition at one sufficiently late level. Indeed,
pull the finitely many open conditions back to that level by iterates
of the dynamics. The depth can be increased at will.

Suppose the perfectoid tilde-limit exists and the point at level zero
belongs to $V$. Choose a dense perfectoid chart above $V$ whose image on
paths lies inside the given neighbourhood. At every sufficiently late
level $n$, whenever $F^{-n}V$ is affinoid, choose a rational open in
$F^{-n}V$ about the projected point and inside the cylinder condition.
All paths through this rational open already lie in the chosen chart.
Its preimage in the chart is rational, since the entire chart at level
$n$ factors through the affinoid $F^{-n}V$. The rational localization is
perfectoid and the finite-level pullbacks remain dense by approximation
of fractions. The new chart therefore has image precisely the smaller
rational cylinder. This proves `window_eventually`, without requiring
the affinoid presentation to be chosen in advance.

For a chart with image exactly the paths above an open $V$ at level
zero, suppose every full inverse image $V_i=F^{-i}V$ is affinoid. All
level maps of the chart factor uniquely through the corresponding $V_i$.
If an ambient stage section is defined on an open about the entire
projection at level $i$, spectral cofinality puts the image of some
$V_{i+k}$ under $F^k$ inside this open. Hence the pullback of that
section comes from a global section of $V_{i+k}$. The union of images
of the affinoid rings is dense, including when transition maps on points
are not surjective. The theorem `PerfectPathChart.window_pairs` gives
the compatible maps of Huber pairs and identifies their maps on points.

The rational cylinder condition also defines an actual affinoid open
of the base. In `AffineOpen.restrict_rational` the completed rational
localization is identified with the restriction of the ambient
affinoid, so its sheaf condition follows from that of the latter. This
step needs no uniformity hypothesis on the base.

A cover by opens with affinoid full inverse images is enough. Suppose
$F^{-n}V$ contains the rational subdomain $W$. For every $m$, the map
$F^m$ on $F^{-(n+m)}V$ factors through the affinoid $F^{-n}V$. The
preimage of $W$ is therefore rational there, and is the entire open
$F^{-m}W$. Thus each chosen rational window begins another affinoid
tower (`rational_preimages`). This places no condition on inverse images
of unrelated affinoids.

### Finite equations and comparison of charts

Use the directed colimit of the rings $A_i$ and the union $D$ of the images of $A_i^+$. A monic relation can be moved to a common level, including the equality of its two sides. Thus $D$ is integrally closed in the colimit, even when some transition maps have kernels. Inverting $v$ recovers the colimit. The neighbourhoods $v^nD$ make $D$ open and bounded. If $x$ is power-bounded then $(vx)^m\in D$ for some positive $m$, so $vx\in D$. This proves uniformity directly. The direct limit topology, its separated completion and the induced maps of pairs are constructed before any sheaf condition is invoked on the resulting spectrum.

The displayed condition is exactly surjectivity of Frobenius modulo $v^p$ on $D$. Choose representatives of the element, root and error coefficient and move their equality to a common level. The forward perfectoidness argument uses the completion theorem for this lattice. Conversely, reflection of Frobenius from a perfectoid completion back to the integrally closed lattice gives the displayed equation. See [perfectoid_iff_finite](../LocalPerfectoid/Questions/Q25/FiniteRoots.lean).

A perfectoid chart with precisely this cylinder as its path image and dense finite-level sections has the same topology on the joint images of the levels as the canonical completion. The two maps have the same tests for membership in the plus rings, since their points project to the same set of paths. Multiplication by successive powers of the common parameter therefore tests smallness simultaneously. The closure of the joint image gives a topological ring isomorphism by density and completeness. Together with shifting the initial level of a path, this proves [chart_iff_finite](../LocalPerfectoid/Questions/Q25/WindowRoots.lean). The rational cylinders above give necessity. In the reverse direction a good cylinder supplies an actual perfectoid chart. The gluing theorem then gives a perfectoid tilde-limit.

### Quasicompactness and points that have no infinite history

Let $W$ be the union of the good opens. If $V$ is good, $F^{-1}V$ has the remaining affinoid tower and cuts out the same cylinder one level later. The chart criterion shows it is good. Thus $F^{-1}W\subseteq W$. The path test covers the path space by the increasing opens $z_n\in W$. By quasicompactness one level suffices. The shift is a homeomorphism, so all zeroth projections belong to $W$.

Take a finite initial cover by opens $U$ having affinoid inverse images. For each such $U$, cofinality gives $k_U$ with $F^{k_U}(F^{-k_U}U)\subseteq W$. Increase all these integers to their maximum $N$. Given any $x$, apply the conclusion to a member containing $F^N(x)$ to get $F^N(x)\in W$. Backward stability gives $x\in W$. Quasicompactness of $X$ now extracts a finite good cover. This is [good_everywhere and finite_windows_iff](../LocalPerfectoid/Questions/Q25/FiniteWindows.lean).

## Finite morphisms and binary Laurent descent

[Finite morphisms](../LocalPerfectoid/Questions/Q25/FiniteCuts.lean) in the target-local definition have full affinoid inverse images on the leaves of suitable finite Laurent refinements. [The module descent theorem](../LocalPerfectoid/Questions/Q25/LaurentFinite.lean) glues arbitrary finite modules across a Laurent cover of a complete Hausdorff strongly noetherian Tate ring and proves bijectivity of both base-change maps. [Gluing the inverse images](../LocalPerfectoid/Questions/Q25/BinaryFinite.lean) gives a finite map on the union. [Laurent descent](../LocalPerfectoid/Questions/Q25/FinitenessDescent.lean) propagates finiteness to every strongly noetherian analytic affinoid chart.

### Finite morphisms and the Laurent descent comparison

Tau Ceti defines a finite morphism target-locally, allowing arbitrary
complete Hausdorff Huber affinoids in the local presentations. Converting
this definition to full affine inverse-image towers requires an affinoid
descent theorem. In particular, the definition by itself gives no reason
why the full inverse image of the *second* chart should be affinoid.

The following steps are formalized.

* At an analytic target point, `finite_pair` gives a complete sheafy Tate
  chart with full inverse image a complete sheafy Tate chart. Choose a
  generator of an ideal of definition having maximal, nonzero value.
  It is a topologically nilpotent denominator on the associated standard
  open. Under the given adic map its image is still topologically
  nilpotent, and the image ideal spans an open ideal. This gives Tate
  rational localizations on both sides. Pullback of rational subdomains
  gives the neighbourhood basis in `finite_basis`.
* Inside any Tate chart of the target, `finite_tree` gives a Laurent
  refinement with full affinoid preimages on its leaves and overlap
  leaves. Indeed, choose the previous neighbourhoods inside the chart.
  A rational subdomain of the chart contained in one such neighbourhood
  is rational there by pullback. The Laurent refinement theorem from
  Problem 9 applies. Thus `affinePullback_iff_cuts` reduces affine
  pullback to gluing over individual binary cuts, which suffices for
  `TowerCover` by `towerCover_of_cuts`.
* `Descent.laurent` proves effective descent of **all finite modules**
  on the two completed Laurent localizations and their completed
  overlap over a complete Hausdorff strongly noetherian Tate ring.
  The gluing is the actual module of compatible pairs. This uses
  Tau Ceti's `PatchingData` and the localization flatness theorems.
  Density on the inverse side follows because restriction is the
  completion of an isomorphism of underlying localizations, even
  though their topologies generally differ.

Here is the proof of the more general `Descent.glue_finite`. Write the
strict square as \(A\to B,C\to D\), with overlap maps \(p,q\). It suffices
that \(B\) be noetherian, \(D\) flat over both sides and \(q\) dense.
No base field, norm, projectivity or uniformity is needed. For a finite
list of left generators \(x_i\) write \(X_i\) for their overlap images.
Approximate them by the overlap images \(Y_i\) of right sections, with
\(Y=(1+E)X\) and every coefficient of \(E\) arbitrarily small. To do this,
write each tensor as a finite sum of pure tensors, approximate the
scalars in \(D\) by images from \(C\), and use the generators to express
the errors.

For small enough \(E\), `matrix_split` solves
\[
  1+p(L)=(1+q(R))(1+E)
\]
with \(1+L\) invertible. Indeed, take a pseudo-uniformizer with images
\(u,v,d\) in \(B,C,D\). Openness of the scalar difference lets us split
every \(E_n\) in a fixed additive neighbourhood of zero as
\(p(L_n)-q(R_n)\) with \(L_n,R_n,q(R_n)\) bounded and all
\(u^nL_n\) small enough for the sum to lie in the chosen neighbourhood
of invertibility. Start with \(E_0=E\) and use
\(E_{n+1}=d^{-1}q(R_n)E\). Making \(E\) small enough keeps this iteration
inside the fixed neighbourhood. Summing \(L_n,R_n\) with respective
weights \(u^n,v^n\) solves the equation. Thus \((1+L)x\) and \((1+R)y\)
give compatible pairs generating on the left. Exactness of the scalar
square gives generation on the right as well.

Choose a finite submodule \(N\) of the compatible pairs generating on both
sides. The kernels of its two comparison maps form another patching
datum by flatness. Its left piece is finite by noetherianity and its
global sections vanish. Indeed, by tensor exactness in the middle, such
a section comes from an element of \(N\), which then maps to zero in both
original pieces. The comparison surjectivity argument applies to these
kernels and forces both to vanish. The two isomorphisms then recover
every compatible pair from \(N\). This proves finiteness and both
base-change identities simultaneously.

`Descent.Effective.join` applies this to finite algebras with given
base-change isomorphisms to the common overlap algebra. The object is
the subalgebra of the product defined by equality on the overlap. Its
two projections give the comparison isomorphisms, so multiplication
descends without a separate cocycle argument.

[Finite algebra descent](../LocalPerfectoid/Questions/Q25/AlgebraFinite.lean) constructs the algebra of matching pairs and proves the two base-change isomorphisms. [Finite models](../LocalPerfectoid/Questions/Q25/FiniteModel.lean) equip finite algebras over complete Hausdorff strongly noetherian Tate pairs with their complete module topology and sheafy finite pair structure.

## Constructing affinoid inverse images from finiteness

### Finiteness on analytic charts

The strengthened chart comparison retains finiteness of Huber pairs.
Let \(A\to B\) be finite and let \(L,M\) be the completed rational
localizations on a domain \(T/s\) in the base and its full preimage.
Suppose only that \(L\) is Tate. Tau Ceti proves that \(L\to M\)
is topologically of finite type. The image of \(B^+\) in \(M\) is
integral over the image of \(L^+\), and the newly adjoined fractions
already belong to this image. Thus a dense subring of \(M^+\) is
integral over the image of \(L^+\).

In a closed-disc presentation of this topologically finite type map,
approximate each coordinate \(x\in M^+\) by such an integral element
\(y\), with \(x-y\) topologically nilpotent. Lift a monic relation
for \(y\) coefficientwise to \(L^+[X]\), say \(P\). Then
\(P(x)=(x-y)z\) with \(z\in M^+\), so \(P(x)\) is topologically
nilpotent. Tau Ceti’s monic-relation criterion gives finiteness of
\(L\to M\) as a morphism of Huber pairs. This argument avoids a
closedness assumption on the integral closure. See
`Descent.finite_dense` and `Descent.localized_finite`.

At any analytic target point in a finite Huber chart choose a generator
of an ideal of definition with largest nonzero value. Restrict to the
corresponding rational open and its full preimage. Both denominators
are topologically nilpotent, so both localizations are Tate. The preceding
argument gives a finite map on the restricted charts. Restrict again to
an arbitrary rational neighbourhood in the new base chart. This gives
`finite_on_basis`, a basis of actual finite Tate charts under Tau Ceti’s
target-local finiteness hypothesis.

For nested Tate affinoids whose full preimages are affinoid, the square
of sections is a pushout of complete sheafy Tate pairs. Indeed, a pair
of compatible maps into any such pair corresponds to compatible maps
of adic spectra. The inclusion of the smaller preimage is an open
immersion, and the compatibility ensures that the test morphism lands
inside its image. When the smaller base ring is strongly noetherian
and the larger map is finite, the algebraic tensor product with its
finite-module topology and integral-closure plus ring gives another
pushout in this category. Uniqueness identifies both pairs, proving
`AffineOpen.preimage_finite` and `FiniteOn.shrink`. The larger base
ring does not need to be strongly noetherian.

The basis and shrinking results give the leaf condition for Laurent
descent. Combining `FiniteOn.of_basis` with `Binary.finite_laurent`
therefore proves `finite_on_strong`. For an empty target chart, its
affinoid spectrum maps uniquely to the source by gluing the empty
cover. This is an open immersion, and the identity map of the original
empty chart presents the finite pullback. There is no nonemptiness
assumption, even when the original finite morphism is between two
different spaces.

### Realising the glued finite algebra

For a square of complete Hausdorff Tate pairs with source \(A\), charts
\(B,C\) and overlap \(D\), assume the underlying algebraic square satisfies
`Effective`. This holds for the completed Laurent square. Suppose the
upstairs pairs \(U,V\) are finite over \(B,C\) and their common sheafy
restriction \(W\) satisfies the two affinoid pushout properties.
Only \(A,D\) need to be strongly noetherian in the assembly theorem.

By `Push.base_change`, each of the maps \(D\otimes_B U\to W\) and
\(D\otimes_C V\to W\) is an isomorphism. Apply `Effective.join` to see
that \(E=U\times_W V\) is a finite \(A\)-algebra and the two base
changes by \(B,C\) recover \(U,V\) via the actual projections.
Give \(E\) its finite module topology and take the integral closure of
the image of \(A^+\) in \(E\) for its plus ring. The resulting pair is
complete, strongly noetherian and sheafy. Each projection is continuous and
preserves plus rings by the finite lifting lemma. To verify the two pushout
properties, first lift a compatible pair of ring maps by ordinary tensor
product universality. The lift is a morphism of Huber pairs by the same
finite lifting lemma applied to the appropriate side. Uniqueness follows
already on underlying rings. This proves `Descent.assemble`.

### Laurent chart maps

Given an actual strongly noetherian affinoid open with ring \(A\)
and \(f\in A\), take the three rational localisations with numerators
\(\{f,1\},\{1\},\{f^2,f,1\}\) and denominators \(1,f,1\cdot f\).
Their rings remain strongly noetherian. On the associated adic spaces
the maps induced by the structure morphisms are open immersions onto
\(|f|\le 1\), \(1\le |f|\) and \(|f|=1\), respectively, for all ranks.
The third immersion factors through both others. The pullbacks on sections
are exactly the canonical restriction maps by continuity and their
agreement on \(A\). The effectiveness theorem for the completed Laurent
square now applies to these actual pullbacks. This is
`AffineOpen.laurent_charts`.

### Descent on nested charts and iteration

Use a finite Laurent tree refining a given open cover of a complete
strongly noetherian chart. At each node demand finiteness on every
strongly noetherian chart with that image. The denominator of the cut
is bounded below by a unit at every point of the current image. The
support criterion for units makes the pulled-back denominator a unit in
the ring of whichever chart was chosen. Dividing there gives one element
whose two Laurent halves and overlap realize the two branches and overlap
of the tree, by comparing valuations at arbitrary rank. This proves
`AffineOpen.chart_descent`.

At the leaves, take the original rational open inside a finite neighborhood.
Its full inverse image is affinoid by rational pullback, and
`FiniteOn.shrink` gives finiteness on the new chart. For an endomorphism
an empty chart supplies its own full inverse image. Its coordinate ring
is zero by the support criterion, so the induced map is finite too.

Each next full inverse image is strongly noetherian because its map from
the preceding coordinate ring is topologically of finite type. Iterating
gives actual strongly noetherian affinoids, with finite transition maps,
for all inverse images of the starting chart. The strongly noetherian
affinoid opens cover every locally noetherian analytic adic space.

### Identifying the glued source

Consider two rational subdomains of a strongly noetherian affinoid which cover it, together with their intersection. Suppose the full inverse images are affinoid, finite over their bases, and the square of base rings is effective. Write $Z$ for the spectrum of the glued finite Huber pair. To see why this is an open in the original source, take the two rational preimages inside $Z$. Each of them represents the pullback on complete sheafy Tate pairs. By the pushout comparisons proved above, this identifies each preimage with the corresponding original open, including its map to the base. This is [open_of_push](../LocalPerfectoid/Questions/Q25/SquareHom.lean).

The two resulting maps to $Z$ agree on the original overlap, by equality of the pair maps out of the glued algebra. The intersection of their images in $Z$ is exactly that overlap by the inverse-image assertions. Hence the maps into the original source glue on $Z$ and give an open immersion. Its image is the union of the original opens and its composite with the given finite morphism agrees on both charts with the map from the glued algebra. This proves [finite_union](../LocalPerfectoid/Questions/Q25/BinaryFinite.lean). Applying it at the cuts gives [finite_laurent](../LocalPerfectoid/Questions/Q25/LaurentJoin.lean). In particular the proof never infers finiteness of a ring map from affinoidness of its source alone.

### The final theorem

For a finite endomorphism $F$ use the constructed towers at every point. [problem25](../LocalPerfectoid/Questions/Q25/FiniteDynamics.lean) then follows from the criterion above. The only use of the map to the perfectoid field spectrum is to supply parameters at the requisite precision. Neither flatness nor compatibility of $F$ with that map is needed. The same file gives the quasicompact form, the universal property for perfectoid sources, and the test for a prescribed stably uniform model.

## Affinoid density in the tilde-limit

[Scholze and Weinstein, Definition 2.4.1](https://arxiv.org/pdf/1211.6357#page=19)
requires density on an affinoid open cover of the candidate limit. The source
ring on a chart is the direct limit over all finite-stage affinoid open
factorizations of the chart. The path homeomorphism is already part of
`PathCone`. The property `ScholzeWeinsteinCover` expresses the density
condition for complete sheafy Tate affinoid charts.

Fix a chart `w`. The small preorder `StageOpen` records a level and an
affinoid open containing the image of that chart at the given level.
Refinement means advancing and factoring through the earlier open. Maps
through open immersions are unique. Thus choosing one presentation per
open gives the same images as using all presentations. In
`stageDiagram` the ring of a finite-stage affinoid is its global section
ring. The chart maps give a cocone and hence a map from the algebraic
colimit in `CommRingCat`. The canonical topological ring isomorphism
identifies the target with the coordinate ring of the limit chart.
The map `stageRingMap` evaluates on each source coordinate as the
corresponding map of Huber pairs (`stageRingMap_ι`).
By the universal property the image on global functions equals
the subring generated by the individual images, even without a
filteredness assumption (`stageColimitMap_range`). This subring is
contained in the earlier set of images of sections from arbitrary opens.
Indeed a sum or product may be formed by pulling to a common later level
and intersecting the two open domains.

Conversely suppose the candidate is perfectoid and satisfies the
arbitrary-open approximation condition. Assume the base is sheafy and
has an affinoid open cover all of whose iterated full inverse images
are affinoid. The window theorem produces arbitrarily small perfectoid
path charts on cylinders over a rational open at some finite level.
All further inverse images of that rational open are again affinoid.
After shifting past the initial levels, the window lifting theorem
gives density already for the union of images from this one sequence
of affinoids (`PerfectPathChart.dense_tail`). To realize such a chart
on the given candidate, adjoin it to a covering family, glue the enlarged
family and use uniqueness over all levels (`realize_on_model`). Thus the
given space has a basis of perfectoid affinoids with dense individual
finite-stage images (`affinoid_density_basis`).

Consequently `sw_tilde_iff` identifies the two conditions on every such
perfectoid model. For a finite self-map of a locally noetherian analytic
adic space over a perfectoid field, `finite_towerCover` supplies the
required base cover. The criterion `problem25_strong` is precisely the
same finite-stage window test as before. Its compact, universal and
specified-model variants are `problem25_strong_compact`,
`problem25_strong_universal` and `problem25_strong_model`. The last
still assumes a sheafy model admitting a stably uniform cover.

## Allowing the parameter to appear later

Fix a prime $p$. Let $F$ be a finite endomorphism of a locally noetherian analytic adic space $X$. No field of definition is needed. A path is a sequence $x_0,x_1,\ldots$ with $F(x_{n+1})=x_n$. For each path we seek an $n$ and an affinoid neighbourhood $V$ of $x_n$. Write $(A_i,A_i^+)$ for complete affinoid presentations of $F^{-i}V$ and $\sigma_{ij}$ for pullback. For $v\in A_m$ write $v_j=\sigma_{mj}(v)$. The following are two alternative tests on $V$.

* **Power test.** Choose $m$ and a pseudo-uniformizer $v\in A_m$ such that $p\in v^p A_m^+$. For every $i\ge m$ and every $a\in A_i^+$ require some $j\ge i$ and $b\in A_j^+$ such that $\sigma_{ij}(a)-b^p\in v_j^p A_j^+$.
* **Trace test.** Choose $m$ and a pseudo-uniformizer $v\in A_m$ such that $p\in v^{2p+2} A_m^\circ$. For every $i\ge m$ and every $a\in A_i^\circ$ require some $j\ge i$ such that
$$
A_j[Z]/(Z^p-v_j^{2p} Z-\sigma_{ij}(a))
$$
contains an element integral over $A_j^\circ$ with trace $v_j$ over $A_j$.

The two tests may use different $m,v$. In each test they are fixed before $i,a$, whereas $j$ may depend on $i,a$. Neither condition involves rings on the limit.

[LateWindow](../LocalPerfectoid/Questions/Q25/LateWindow.lean) identifies the power test with the existence of a perfectoid chart on the cylinder $x_n\in V$. To form the uniform completion take any pseudo-uniformizer on the initial affinoid, which exists by the Tate property. The [tower comparison](../LocalPerfectoid/Questions/Q18/PlusTrace.lean) detects perfectoidness of this completion by either test on the original rings. In particular it supplies the small parameter at a finite stage when the completion is perfectoid. There is no need to lift a small parameter to $A_0$. The cylinder criterion also shows that the answers are independent of the affinoid presentations. On a perfectoid tilde-limit, rational refinements of full preimages provide these cylinders around each path at every sufficiently late level, inside any given neighbourhood. Conversely such cylinders cover the path space and the chart gluing theorem applies.

[LateCompact](../LocalPerfectoid/Questions/Q25/LateCompact.lean) reduces this to a finite cover of $X$ when $X$ is quasicompact. Let $U$ be the union of the good opens. Pullback shifts the cylinder by one, so $F^{-1}U\subseteq U$. The opens $x_n\in U$ therefore form an increasing cover of the compact path space, and a single level works. The shift is invertible on paths, so level zero works too. For a finite affinoid cover of $X$, apply cofinality on each tower of full preimages to see that $F^N(X)\subseteq U$ for one $N$. Backward stability gives $X=U$, even at points without infinite prehistories. Take a finite subcover.

[IntrinsicDynamics](../LocalPerfectoid/Questions/Q25/IntrinsicDynamics.lean) uses the colimit over affinoid factorizations. Either test, applied along every path, is equivalent to existence of a perfectoid tilde-limit. The perfectoid model represents compatible maps from all sheafy spaces with a basis of uniform affinoids, including perfectoid spaces. A specified tilde-limit is perfectoid exactly when it passes the test, is sheafy and has a stably uniform affinoid cover. Necessity of the latter two conditions follows by taking perfectoid charts. For sufficiency, the comparison theorem identifies the model with the perfectoid one over the tower. The two tests allow $j$ to depend on the element. The bounded iteration result for strict affinoids uses extra hypotheses.

## Fibre and rational cover tests

Call an open good if it is affinoid, its full inverse images under the iterates are affinoid and its tower passes either of the two equivalent tests above. In each case the parameter may first appear at a later level. As above let $F$ be a finite endomorphism of a locally noetherian analytic adic space $X$. The following are equivalent.

1. The tower admits a perfectoid tilde-limit at $p$.
2. For every point $y$ there is an integer $n\ge 0$ such that every point of $F^{-n}(y)$ has a good neighbourhood.
3. For every quasicompact subset $K$ of $X$ there exists $N$ such that, for every $n\ge N$, finitely many good opens cover $F^{-n}(K)$.
4. Fix any open cover of $X$ by strongly noetherian affinoids. For each member $V$ there is an $N$ such that, for every $n\ge N$, the affinoid $F^{-n}(V)$ has a finite rational cover by good opens.

In (4) the assertion holds for every choice of complete affinoid presentations of these inverse images. To prove sufficiency it is enough to exhibit one such cover at one level for each member, in one presentation. Indeed, given a path starting in $V$, its point at that level lies in one of the good opens. Similarly (2) implies the path criterion, and (3) applied to a singleton implies (2). These implications use all adic points, including higher ranks.

For necessity fix a full tower of affinoid preimages of $V$. Its cylinder of paths with $x_0\in V$ is quasicompact. At level $n$ let $D_n$ be the union of the good rational subdomains of $F^{-n}(V)$. Pullback of a rational subdomain is rational, and pullback of a good open shifts its cylinder by one stage. Hence $F^{-1}D_n\subseteq D_{n+1}$. The perfectoid chart refinement theorem gives a good rational neighbourhood of $x_n$ at some stage for each path in the cylinder. The resulting increasing open cover of the cylinder therefore works at a single $n$.

By [affine cofinality](../LocalPerfectoid/Questions/Q25/AffineCofinal.lean) some $k$ satisfies
$$
 F^{-n-k}(V)\subseteq F^{-k}D_n \subseteq D_{n+k}.
$$
The same inclusion in the corresponding good locus holds at every later level. Take a finite subcover at each such level. This proves (4) even when some of the points have no infinite prehistory. A finite subcover of $K$ by the initial affinoids and the maximum of their thresholds give (3). The Lean proofs are in [EventualCover](../LocalPerfectoid/Questions/Q25/EventualCover.lean) and [RationalEventual](../LocalPerfectoid/Questions/Q25/RationalEventual.lean).

The threshold can depend on the initial affinoid. The level witnessing the power congruence or trace equation can depend on the element. These equivalent tests therefore make no assertion about a finite running time.
