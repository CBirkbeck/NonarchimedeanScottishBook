# Alternative induction using a formal parameter

**Alternative proof for review.** Let $K$ be a perfectoid field, $A$ a perfectoid Banach $K$-algebra, and $B$ a Tate affinoid $K$-algebra. Write
$$
 T_n=K\langle X_1,\ldots,X_n\rangle,\qquad
 C=A\langle X_1,\ldots,X_n\rangle,\qquad B=T_n/J .
$$
We claim that $A\widehat\otimes_K B$ is sheafy. We allow every ideal $J$, including those for which $B$ is nonreduced. Here affinoid means a quotient of a finite-variable unit-radius Tate algebra. The [Lean theorem](../LocalPerfectoid/Questions/Q32/IndMain32.lean) proves the full conclusion by [scalar finite differences](Problem32.pdf). This earlier argument uses a formal variable instead and has no separate Lean verification.

The key step is a norm estimate for a single operator $t-H$ on a finite module. We translate the variable $t$ by a small indeterminate. A monic polynomial annihilating $H$ then supplies a lower bound. A finite succession of Laurent covers suffices to make this bound work, including on the boundaries of the original rational charts.

## 1. The simultaneous induction

The ring $C$ is stably uniform by Scholze and Weinstein, [*Berkeley Lectures on p-adic Geometry*, Propositions 6.3.3 and 6.3.4](https://people.mpim-bonn.mpg.de/scholze/Berkeley.pdf#page=57). A *chart* $D$ here means the ring obtained by any finite succession of completed rational localisations starting from $C$, including $C$ itself. All these rings are stably uniform. For every simple Laurent cover of such a chart, with pieces $D_1,D_2$ and intersection $D_{12}$, we have the exact sequence
$$
 0\longrightarrow D\longrightarrow D_1\oplus D_2
 \longrightarrow D_{12}\longrightarrow 0 .
 \tag{L}
$$
Indeed stable uniformity gives sheafiness, and surjectivity of the last difference map follows from the Laurent decomposition. See Kedlaya and Liu, [*Relative $p$-adic Hodge theory: Foundations*, Lemma 2.4.22 and Theorem 2.4.23](https://arxiv.org/pdf/1301.0792#page=46).

Each chart is a Banach $K$-algebra. One may construct a rational localisation by taking the Hausdorff quotient of a Tate algebra by the relations for the fractions. Use the spectral norm on each chart. To see the equivalence with the original norm, put $\rho(x)=\lim_m\|x^m\|^{1/m}$ and fix $\pi\in K$ with $0<q=|\pi|<1$. If $|\lambda|\rho(x)<1$ then $\lambda x$ is power-bounded, so $\|\lambda x\|$ is bounded by the uniformity constant. Taking $\lambda$ among the integral powers of $\pi$ gives $\|x\|\leq C_0\rho(x)/q$ for a fixed $C_0$, including the case $\rho(x)=0$. The spectral norm is power-multiplicative and submultiplicative by its definition. For the ultrametric inequality, expand $(x+y)^m$ and bound the norms of the powers of $x,y$ by the same fixed equivalence constant times the corresponding powers of their spectral norms. The binomial coefficients have norm at most one, so taking $m$-th roots and passing to the limit gives $\rho(x+y)\leq\max(\rho(x),\rho(y))$. The power-bounded elements form its closed unit ball, and all restrictions contract this norm. Zero charts can be omitted from norm estimates.

Fix the total number $n$ of variables. For $0\leq m\leq n$ write $T=T_m$ for the algebra in the first $m$ variables. We prove simultaneously for every chart $D$ that

* $D$ is flat over $T$.
* For each finite $T$-module $M$, the algebraic module $D\otimes_T M$ is Hausdorff for the quotient seminorm from any finite list of generators of $M$, hence is Banach.

In the second assertion, any two lists give equivalent norms by expressing each through the other. Maps induced by module homomorphisms are bounded by lifting the images of finitely many generators. Only the first $m$ variables enter the tensor product. The chart may use all $n$ variables. When $m=0$ both assertions follow from finite-dimensional linear algebra over $K$.

Assume the assertions for $S=T_{m-1}$ and write $T=S\langle Z\rangle$. For every finite $S$-module $M$ put $N_D=D\otimes_S M$. Tensoring (L) over $S$ with $M$ preserves exactness since $D_{12}$ is $S$-flat. The first map on the resulting Banach modules is injective with closed image. The open mapping theorem therefore bounds the norm of an element by a constant times the maximum of the norms of its two restrictions. Iterating, for any fixed finite succession of binary Laurent covers with leaves $W$,
$$
 \|v\|_{N_D}\leq C_{\mathcal W}\max_W\|v|_W\|_{N_W}.
 \tag{1}
$$
We use the same generators on every chart. Apart from (L), this estimate requires only the induction hypotheses in $m-1$ variables.

## 2. A finite module over one fewer variable

It suffices initially to consider $M=T/J$ with $0\ne J\ne T$. After a change of coordinates in the first $m$ variables, $J$ contains a monic polynomial
$$
 f(Z)= Z^d+\sum_{i<d} b_i Z^i,\qquad
 b_i\in S,\quad \|b_i\|\leq 1,\quad d\geq 1 .
 \tag{2}
$$
Such changes also give automorphisms of $C$ fixing the other variables, and transport charts to charts. Thus the induction hypothesis over $S$ applies in the new coordinates.

Here are details of the reduction. Scale a nonzero member of $J$ to Gauss norm one and reduce it to a nonzero polynomial over the residue field. Substitute $X_i+Z^{e_i}$ for $X_i$ for $i<m$, with $e_i$ successive powers of an integer larger than all the exponents in the reduction, starting with its first power. The highest $Z$-degrees contributed by distinct monomials are distinct by uniqueness of base expansion, and the leading coefficient after reduction is a nonzero scalar. The substitution and its inverse are contractive. Divide by the unit coefficient of $Z^d$ to write the resulting series as $p+u$, where $p$ is monic of degree $d$ with coefficients of norm at most one and $\|u\|<1$.

Polynomial division by $p$ does not increase the maximum of the quotient and remainder norms beyond the input norm. By density, $(a,r)\mapsto ap+r$ is an isometric isomorphism $T\oplus S[Z]_{<d}\to T$ of Banach $S$-modules. Replacing $p$ by $p+u$ changes this map by an operator of norm less than one, so its inverse still has norm at most one by the geometric series. Dividing $Z^d$ this way gives $Z^d=a(p+u)+r$ with $\|r\|\leq1$. This gives (2) with $f=Z^d-r$. The case $d=0$ would force $J=T$. The same division argument gives
$$
  T=fT\oplus S[Z]_{<d},\qquad T/(f)\simeq S[Z]/(f).
 \tag{3}
$$
In particular $M$ is finite over $S$. This also proves noetherianity of the Tate algebras by induction, since $J/(f)$ is finite over the noetherian ring $S$.

Let $H$ be multiplication by $Z$ on $M$, viewed as an $S$-linear endomorphism. Thus $f(H)=0$. We continue to write $H$ for the induced bounded endomorphism of $N_D$, and $t$ for the image of $Z$ in $D$. We will show that $t-H$ on $N_D$ is injective with closed image.

## 3. A translation defined on the original chart

For all sufficiently large integers $k$ there is a contractive homomorphism
$$
 \tau_k:D\longrightarrow D\langle Y\rangle,\qquad
 t\longmapsto t+\pi^kY,
 \tag{4}
$$
fixing $A$ and the remaining variables, in particular $S$. Evaluation at $Y=0$ recovers the identity. Equip $D\langle Y\rangle$ with the Gauss norm. It is power-multiplicative. For a nonzero series take the largest index $j$ attaining its norm. In the coefficient of degree $hj$ of its $h$-th power, the term consisting of $h$ copies of the $j$-th coefficient has strictly larger norm than every other term, and its norm is the $h$-th power of the Gauss norm.

For clarity, construct (4) up the given tower of charts with fixed target $D\langle Y\rangle$. At the start substitute $t+\pi^kY$ in the map from $C$. The result converges pointwise as $k\to\infty$ to the constant-series restriction by polynomial approximation. At the next rational localisation the denominator has an invertible limit, so it remains invertible for large $k$. The finitely many fractions converge to power-bounded limits in $D$ and thus eventually have Gauss norm at most one. The universal property gives the extended continuous map. Any continuous $K$-algebra map between these power-multiplicatively normed algebras is contractive, by applying its bound to successive powers and taking roots. Convergence on the dense algebraic localisation therefore gives convergence everywhere on the completed localisation. This proves the claim by finite induction. The assertion at $Y=0$ also follows by uniqueness at each stage.

For any further chart $W$ of $D$, let $N_W\langle Y\rangle$ be the Banach module of null sequences in $N_W$ with the supremum norm. Series act by convolution, with the usual norm bound. Applying (4), then restriction to $W$, to the coefficients of a presentation of $v\in N_D$ gives a contraction
$$
 L_{k,W}:N_D\longrightarrow N_W\langle Y\rangle .
$$
Explicitly $d'\otimes u$ maps to the series with coefficients $a_j\otimes u$ if $\tau_k(d')|_W=\sum a_jY^j$. The formula is balanced because $\tau_k$ fixes $S$, and contraction follows by taking the infimum over lifts to a finite free module. The constant coefficient is $v|_W$. As $H$ comes from $M$ we have
$$
 L_{k,W}((t-H)v)=(t+\pi^kY-H)L_{k,W}(v).
 \tag{5}
$$

## 4. Choosing a dominant coefficient on a finite Laurent cover

Write $f(t+U)=\sum_{i=0}^d c_i U^i$ in $D[U]$. Here $c_d=1$ and $\|c_i\|\leq1$. Choose $\binom{d+1}{2}+1$ positive integers $k$, spaced three apart, all large enough for (4). Let $b$ be the largest and $M_0=db+2$.

For each $i<d$ carry out the successive Laurent tests
$$
 |c_i|\leq q^e\quad\hbox{or}\quad |c_i|\geq q^e,
 \qquad e=1,\ldots,M_0 ,
$$
by using $c_i/\pi^e$ as Laurent parameter. On the second branch record $s_i=e$ and finish testing this coefficient. On the first branch continue to the next exponent. If all tests take the first branch leave $i$ unrecorded. Perform these tests for every coefficient, and set $s_d=0$. Both branches are kept, including equality. On each nonzero leaf $W$, a recorded coefficient is a unit with
$$
 \|c_i^{-1}\|_W\leq q^{-s_i},\qquad \|c_i\|_W\leq q^{s_i-1}.
$$
For $i=d$ these bounds follow from $c_d=1$. For unrecorded indices we have $\|c_i\|_W\leq q^{M_0}$. These are norm bounds in the rings themselves, since the indicated fractions become power-bounded by rational localisation.

On this leaf each pair of recorded indices $i\ne j$ excludes at most one candidate $k$ by the condition
$$
 |(s_i+ki)-(s_j+kj)|<2.
$$
Indeed the integer difference changes by at least three between consecutive choices. At least one $k$ remains. Choose $j$ minimizing $s_j+kj$ among the recorded indices. This minimum is at most $kd\leq db$, and all other recorded values exceed it by at least two. For $a=c_j\pi^{kj}$ this gives
$$
 a\in W^\times,\qquad
 \|a^{-1}c_i\pi^{ki}\|_W\leq q\quad(i\ne j).
 \tag{6}
$$
Unrecorded indices satisfy the stronger bound $q^2$. This construction takes place entirely within $D$ and needs no assertion about extending a neighbourhood across a rational boundary.

## 5. The lower bound

On $N_W\langle Y\rangle$, multiplication by $Y^j$ is an isometry. By (6) the operator $a^{-1}f(t+\pi^kY)$ differs from this isometry by an operator of norm at most $q<1$, so it too is an isometry. Put $u=t+\pi^kY$. Since $H$ commutes with scalars and $f(H)=0$, polynomial division gives a bounded operator $Q$ with
$$
 f(u)=f(u)-f(H)=Q(u-H),\qquad
 Q=\sum_{\ell=1}^d b_\ell\sum_{h=0}^{\ell-1}u^{\ell-1-h}H^h,\quad b_d=1 .
$$
Apply this identity to $z=L_{k,W}(v)$ and use (5). We find
$$
 \begin{aligned}
 \|v|_W\|&\leq\|z\|=\|a^{-1}f(u)z\|\\
 &\leq\|a^{-1}\|_W\,\|Q\|\,\|(t-H)v\|_{N_D}.
 \end{aligned}
$$
Taking a maximum over the finitely many leaves, then applying (1), proves $\|v\|\leq C_D\|(t-H)v\|$ for a finite constant. This is the required strict injectivity. Completeness of $N_D$ gives closedness of the image.

## 6. Returning to algebraic modules

All tensor products in the next calculation are algebraic. For $P=T\otimes_S M$ there is an exact sequence of $T$-modules
$$
 0\longrightarrow P\xrightarrow{Z-H}P
 \xrightarrow{\;\mu\;}M\longrightarrow0,\qquad
 \mu(g\otimes u)=g u .
 \tag{7}
$$
Indeed multiplication by $f$ on $T$ has an $S$-linear left inverse by (3). It remains injective on $P$, where $f(Z)=Q(Z,H)(Z-H)$ by the polynomial identity in Section 5 and $f(H)=0$. In the cokernel of $Z-H$ every tensor reduces to $1\otimes u$ by division modulo $f$ and the relation $Z=H$. Thus $u\mapsto [1\otimes u]$ is inverse to the induced map to $M$.

The inclusion $S\to S\langle Z\rangle=T$ is flat. For a direct proof, take a resolution of a finite $S$-module by free modules of finite rank in each degree. In positive degrees all images are closed, being kernels. Each map onto such an image is open by the Banach open mapping theorem. Thus a null sequence of cycles lifts to a null sequence of primitives. After tensoring with $T$, the complex in positive degrees is just this coefficientwise complex of null sequences, so it remains exact there. Applying the ideal criterion proves the asserted flatness.

More explicitly, lift $H$ to a chain map on a free $S$-resolution $F_\bullet$ of $M$. Lift the images of basis vectors in degree zero through the augmentation. In the next degree the desired boundary of each image is already a cycle by the preceding commutation identity, so exactness supplies the lift. Repeat in all degrees. Put $P_\bullet=T\otimes_S F_\bullet$ and let $g$ denote $Z$ minus the lifted operator. By flatness $P_\bullet$ resolves $P$. The complex with degree $i$ term $P_{i-1}\oplus P_i$ and differential
$$
 (x,y)\longmapsto(-\partial x,gx+\partial y)
$$
is the mapping cone of $g$. Its homology sequence and (7) show that it resolves $M$. Tensoring with $D$ over $T$ gives the cone on $D\otimes_S F_\bullet$. By induction $D$ is $S$-flat, so the latter complex has only degree-zero homology $N_D$. Consequently
$$
 \operatorname{Tor}_1^T(D,M)=\ker(t-H)=0,\qquad
 D\otimes_T M\simeq N_D/(t-H)N_D .
$$
This proves flatness by the ideal criterion, since $M=T/J$ and the two excluded ideals are automatic. The quotient on the right is Banach by Section 5. Its norm is exactly the quotient norm obtained using the chosen finite $S$-generators of $M$ as $T$-generators, by taking successive quotients of the same finite free $D$-module. Changing to the single generator $1$ of $T/J$ gives an equivalent norm. Hence $JD$ is closed.

To finish the induction, let $L\subset T^r$ be a submodule. We prove that its image $L_D$ after scalar extension in $D^r$ is closed by induction on $r$. Project to the first coordinate, obtaining an ideal $I$ and kernel $L'\subset T^{r-1}$. Flatness identifies the kernel of $L_D\to ID$ with $L'_D$. If $x_j\in L_D$ tends to $x$, the first coordinate of $x$ lies in the closed ideal $ID$. Subtract a fixed lift of that coordinate from the sequence and its limit. The new first coordinates tend to zero. Choose finitely many elements of $L$ projecting to generators of $I$. The corresponding surjection $D^h\to ID$ is open, so the new first coordinates lift to vectors in $D^h$ tending to zero. Subtract the associated linear combinations of the chosen elements of $L$. The adjusted sequence has zero first coordinate and the same adjusted limit. Apply closedness of $L'_D$ by induction, starting at $r=0$. Taking a presentation of any finite $T$-module now proves the second assertion for that module. This completes both inductions.

## 7. Quotients and sheafiness

Take $m=n$. We use the complete Hausdorff tensor product. The completed tensor product in the question identifies with $C/\overline{JC}$ by the universal property of the completed tensor product and the Tate algebra. A compatible pair of maps from $A$ and $T_n/J$ amounts to a map from $C$ annihilating $JC$. The induction removes the closure, giving $C/JC$.

Fix any ring of integral elements on the quotient. No uniformity assumption on $C/JC$ is needed. Every rational chart on this quotient has the form $D/JD$. Indeed lift the numerator and denominator data to $C$ and add generators of $J$ as extra numerators, appending the denominator itself if necessary. The new data generate the unit ideal, since they do so modulo $JC$ and include generators of $JC$. In the universal property of the lifted rational chart $D$, imposing $J=0$ makes the extra fractions zero. This identifies the desired chart with $D/\overline{JD}$, which is $D/JD$ by the induction. The construction commutes with restriction by uniqueness. Lifting a Laurent parameter from $D/JD$ to $D$ gives the same identifications on both Laurent pieces and their intersection.

Tensor (L) over $T_n$ with $T_n/J$. It remains exact because $D_{12}$ is $T_n$-flat. The result is precisely the augmented Laurent sequence for the quotient chart, including surjectivity at the last term. The Laurent criterion of Kedlaya and Liu, [Proposition 2.4.21](https://arxiv.org/pdf/1301.0792#page=45), gives sheafiness on every rational cover. This proves the claimed statement for arbitrary $J$ in the Tate affinoid formulation of Problem 32.
