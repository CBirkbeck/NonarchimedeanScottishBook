# Integral approximation from weighted Kummer projections

This continues the [elementary Fourier construction](Problem20Fourier.md). It proves the one-equation estimate with the same exponents for all rings, including rings with $p$-torsion. The Fourier approximation, the construction of compatible finite formulas from the single-step traces, and the limiting argument are all Lean-checked. The [result](../LocalPerfectoid/Questions/Q20/UniformApprox.lean) is `ScottishTwenty.Fourier.uniform_approximation`, giving `ScottishTwenty.Fourier.algebraic_approximation`.

## Algebraic trace formulas

Let $S$ be integral perfectoid, $R=S[1/p]$, and fix $t_m$ with $t_{m+1}^p=t_m$ and $p=\varepsilon t_0$ for a unit $\varepsilon\in S$. These exist by the integral perfectoid criterion. Write $I$ for the integral closure of the image of $S$ in $R$. Use the scalar map $\mathbf Z_p\to S$ from $p$-adic completeness and its extension $\mathbf Q_p\to R$. If $R=0$, reducedness gives $p=0$ and the desired assertion holds with $h=x$.

Choose a compatible system $\zeta_s$ of primitive $p^s$-th roots in $K=\overline{\mathbf Q}_p$. For $y\in H_s=\mu_{p^s}$ write $y=\zeta_s^{m_s(y)}$ with $0\le m_s(y)<p^s$. For a unit $u\in S$, the finite trace formula asks for a single table $T(y,a)$ with values in $R$, defined on $H_s\times\mathbf Q(H_s)$ for every $s>0$, with the following property. At each level, in an injective scalar extension $R\to B$ that contains the chosen scalars from $K$ and a root $U^{p^s}=u$, there are finitely many weights $w_i$, automorphisms $\sigma_i$ of $K/\mathbf Q_p$, and integers $r_i\ge0$ with
$$
 \sum_i w_i=1,\qquad t_3w_i\text{ integral over } S,\qquad
 T(y,a)=\sum_i w_i y^{r_i}\sigma_i(a)U^{m_s(y)}.
$$
Here and below the equalities in $B$ implicitly apply the relevant scalar maps. No compatibility of the various $B$ or finite index sets is needed. This is precisely `ScottishTwenty.Fourier.TraceFormula`, extending $T$ arbitrarily off the indicated union.

Use two independent towers of **full** monic root algebras over $R$. One starts at $U_0=u$ with $U_{s+1}^p=U_s$. The other starts at $Z_0=1$ with $Z_{s+1}^p=Z_s$. Each step is free of rank $p$ by polynomial division. Start the lattices with $S\to R$ and apply the scaled-coordinate construction of [Kummer](../LocalPerfectoid/Questions/Q20/Kummer.lean) to each step. The successive lattices have compatible images of the $t_m$, surjective Frobenius modulo $p$ and integral image over $S$. The new Kummer root and its inverse belong to each new lattice. These assertions follow from the single-step Kummer calculations and transitivity of integrality.

For the first $Z$ step use the retraction
$$
 P_1^Z(z)=\frac{\mathrm{Tr}(z)-z(1)}{p-1}.
$$
This is defined integrally on the original lattice because $p-1$ is a unit in $S$ by $p$-adic completeness. At every other transition from level $s$ to $s+1$ use the retraction $z\mapsto\mathrm{Tr}(v z)$ with a trace-one weight from the explicit Kummer calculation at index $m=s+5$. After multiplication by $t_{s+5}$ it is integral over $S$. The compositions $P_s^U,P_s^Z$ restrict on earlier levels to the earlier compositions.

For $y\in H_s$ put $F(y)=P_s^U(U_s^{m_s(y)})$. This is independent of the level since $m_{s+1}(y)=p m_s(y)$. For $a\in\mathbf Q(H_s)$ take the least positive level $l$ at which $a$ is a polynomial in $\zeta_l$ over $\mathbf Q_p$. Indeed $\mathbf Q_p[\zeta_s]$ is a field containing $H_s$. Choose one such polynomial $Q$ at that least level, and put $G(a)=P_l^Z(Q(Z_l))$. At level $s\ge l$ the same value is $P_s^Z(Q_s(Z_s))$ for $Q_s(X)=Q(X^{p^{s-l}})$, with $Q_s(\zeta_s)=a$. This construction does not require defining a field embedding into a quotient of the full tower. Set $T(y,a)=F(y)G(a)$.

Use $B=(R\otimes_{\mathbf Q_p} K)[U]/(U^{p^s}-u)$ as scalar extension. The inclusion of $R$ is injective by faithful scalar extension and the monic basis theorem. To expand the trace at a single step over any ring morphism from the previous level to $B$, take all evaluations at the $p$-th roots $\zeta_1^i W$, where $W^p$ is the previous root image. The trace agrees with the sum of these evaluations by checking the power basis. For the first $Z$ step the subtraction discards just the trivial evaluation. Consequently the $Z$ evaluations always use roots $\zeta_s^q$ with $p\nmid q$. Each gives an automorphism of $K/\mathbf Q_p$ on the input coefficients because $\Phi_{p^s}(X+1)$ is Eisenstein at $p$ and $K/\mathbf Q_p$ is normal. The $U$ evaluations give $\zeta_s^r U$, whose $m_s(y)$-th power is $y^r U^{m_s(y)}$.

At each level the weights in each expansion add to one. Every weight $w$ at level $s$ satisfies $t_4 w=t_{s+4}a$ with $a$ integral over $S$. This starts with weight one at level zero. The special first cyclotomic weights $1/(p-1)$ satisfy it by $t_4=t_5^p$. The induction step follows from $t_{s+4}=t_{s+5}^p$ and integrality after multiplying the next weight by $t_{s+5}$. In the product expansion for $T$, the product of one weight from each tower becomes integral after multiplication by $t_3=t_4^p$ for all primes including two. This proves the trace formula.

## Limit with principal quotients

For $f=x^p+pz$ take $u=1+t_1 f$, a unit, and let $v=u^{-1}$. For the Fourier sequence $a_j$ of levels $N_j$ define
$$
 A_j(y)=(p/t_2)T(y,a_j(y)),\qquad h_j=p^{-1}\sum_y A_j(y).
$$
Use zero outside $H_{N_j}$. All these calculations begin in $R$. A cyclotomic coefficient of valuation at least $n\in\mathbf N$ becomes a multiple of $p^n$ in the integral closure in $B$. Indeed after division its monic minimal polynomial over $\mathbf Q_p$ has coefficients in $\mathbf Z_p$, by the definition of the spectral norm on $K$. Conversely, integrality of an element of $R$ in $B$ descends by injectivity. The scaled weights $w_i'=p w_i/t_2$ are integral over $S$, and $t_1 w_i'$ is divisible by $p t_4^2$ in the integral closure. The second assertion uses $p^3\ge p^2+p+2$ with equality at $p=2$. The integral and Cauchy bounds on the coefficients $A_j$ follow by using a common trace formula at any level large enough for both arrays. In particular no section of a quotient map of Banach spaces is used.

The difference of each $a_j$ from $\delta_{\zeta_1}-\delta_1$ has valuation at least $1/p+1/p^2$. Hence each coefficient difference after applying a twist is a multiple of $t_1$ in the integral closure, by taking its $p$-th power. Likewise the difference $W-1-t_2x$ for any $W$ satisfying $W^p=1+t_1f$ is a multiple of $t_1$, again by taking $p$-th powers modulo $p$. Applying this to $W=\zeta_1^{r_i}U^{p^{N_j-1}}$ and using the scaled weight estimate gives $h_j-x\in t_4^2 I$.

Put $d=p^3+1$. For each ordered $d$-tuple $\mathbf y$ at a common level $s$, the carry
$$
 c(\mathbf y)=\left\lfloor p^{-s}\sum_i m_s(y_i)\right\rfloor
$$
is independent of level. Define
$$
 b_j=\sum_{\mathbf y\in H_{N_j}^d}
 \left(\prod_i A_j(y_i)\right)t_1v\sum_{\ell<c(\mathbf y)}v^\ell.
$$
These are Cauchy in $I$ because the weights are integral and the carries are independent of level. The finite geometric sum gives the exact equality
$$
 p^d h_j^d - f b_j=\sum_{\mathbf y}\left(\prod_i A_j(y_i)\right)v^{c(\mathbf y)}.
$$
Expand only the right hand side in $B$. For each choice of $d$ independently twisted summands, the product of the $U$-powers times $v^{c(\mathbf y)}$ is exactly $U^{m_s(\prod_i y_i)}$. Grouping by $\prod_i y_i$ leaves the finite Fourier product coefficients. Their valuations tend uniformly to infinity, so the displayed error belongs to $p^n I$ for every $n$ at all sufficiently large indices. There is no degree factor from the auxiliary splitting algebra or a second projection.

For each $m$, $t_m I$ is contained in the image of $S$. Here is the argument allowing $p$-torsion. The image of $S$ in $R$ is closed under $p$-th roots. To remove one denominator $t_1$ from $a/t_1$ with $(a/t_1)^p=b$ in $R$, the element $a^p-t_1^p b$ is killed by $t_1$ in $S$ since $S$ is reduced. It equals $w^p$ for a $w$ killed by $p$ and $t_1$, by the integral perfectoid torsion calculation in Tau Ceti. Then $(a-w)^p=t_1^p b$, so $t_1\mid a-w$ by relative Frobenius injectivity. Repeating removes all denominators. For $y\in I$ one fixed power of $p$ sends every $y^i$ into the image of $S$ by finite generation. Hence $(t_m y)^{p^r}$ belongs to this image for sufficiently large $r$, proving the inclusion.

After taking a subsequence, lift the increments of both $h_j$ and $p b_j$ to increasingly high powers of $p$ in $S$ and sum them there. Choose the first lift of $h_j$ in $x+t_4 S$. The resulting limits $h,q$ satisfy $p\mid(h-x)^{p^4}$ and $p(p^{d+1}h^d-fq)=0$ by separatedness, since $p$ kills the kernel of $S\to R$. In $S/(f)$ one has $p^{d+2}h^d=0$ and $h^{p^5}\in p(S/(f))$ by Frobenius. Consequently
$$
 f\mid h^{p^5(d+2)+d},\qquad p\mid(h-x)^{p^4}.
$$
The limit argument requires neither closedness nor saturation of $(f)$ and does not lift $S$ to a torsion-free ring.

## Descent from a perfectoid ring with a finite group action

Let $A\to P$ be a topological embedding of complete Hausdorff perfectoid Tate rings. Assume a finite group $G$ acts continuously by $A$-algebra automorphisms on $P$ with $P^G=A$. The extension need not be étale. There is no coprimality condition on $|G|$. By orbit polynomials the extension is integral. Power-bounded elements of $P$ are integral over $A^\circ$ by applying the same argument to their orbits and reflecting boundedness.

Take an integral Swan-seminormal $A$-algebra $B$ and $b\in B$ satisfying a monic equation split by $x_i\in P$. [Evaluation.lean](../LocalPerfectoid/Questions/Q20/Evaluation.lean) constructs an injection $B\to R$ into a reduced integral extension and a map $P^\iota\to R$ sending the root tuple to $b$. The argument uses algebraic field points, so it applies even where different roots coincide. To include the group action, enlarge the tuple to $g x_i$ indexed by $G\times\iota$ and use the identity slice for evaluation.

For a bounded tuple $y$, impose $z_i-z_j\in\sqrt{(y_i-y_j)}$. [CollisionAction.lean](../LocalPerfectoid/Questions/Q20/CollisionAction.lean) and [CollisionFamily.lean](../LocalPerfectoid/Questions/Q20/CollisionFamily.lean) give the Swan condition and induced group action for this subalgebra of the product. The residue fields of $B$ are perfect by [Residues.lean](../LocalPerfectoid/Questions/Q20/Residues.lean). In residue characteristic $p$, first take roots modulo $p$ in $A^\circ$ and clear the denominator of an element of $A$ by a $p$-th power of a pseudo-uniformizer. Perfection passes to the algebraic residue extensions. The fixed-tuple conductor argument can therefore be applied. [Cover.lean](../LocalPerfectoid/Questions/Q20/Cover.lean) obtains the presentation for bounded tuples without assuming any descent map on the fixed tuples.

[BoundedLift.lean](../LocalPerfectoid/Questions/Q20/BoundedLift.lean) and [LiftFamily.lean](../LocalPerfectoid/Questions/Q20/LiftFamily.lean) replace a lift of a bounded element by a bounded tuple after multiplying the value by a pseudo-uniformizer. The precision argument removes this scaling. [Scaled.lean](../LocalPerfectoid/Questions/Q20/Scaled.lean) proves the conclusion for elementwise splitting over $P$. [Mono.lean](../LocalPerfectoid/Questions/Q20/Mono.lean) needs a splitting equation only for a single algebra generator, since evaluating polynomials on that tuple lifts every bounded element. It also covers arbitrary integral Swan-seminormal subalgebras of finite powers of $P$.

The existence of the required perfectoid ring with finite group action is a separate issue. The ordered-root construction of [Section 5](review/Problem20.md#5-ordered-roots-and-perfectoidization) has not been verified here.

## A full nonsplit Kummer algebra

[KummerPerfect.lean](../LocalPerfectoid/Questions/Q20/KummerPerfect.lean) proves the following result. Let $A$ be a nonzero complete Hausdorff perfectoid Tate ring with $p$ invertible, $S=A^\circ$, $u\in S^\times$, and $B=A[X]/(X^p-u)$. Write $U$ for the integral closure of $S$ in $B$. Let $L$ be the subring generated by $S$ and the translated and scaled Kummer coordinates from the elementary Kummer construction. We know $L\subset U$ and Frobenius on $L/p$ is surjective. The missing fact for Frobenius on $U/p$ is
$$
 t_m U\subset L\qquad(m>0).
$$

To see this, choose a coordinate $z\in L$ with $X=a+cz$, $a\in S$, $c=\prod_{i=1}^m t_i$. In $L\otimes_S L$ let $x=X\otimes1$ and $x'=1\otimes X$. The divided difference
$$
 H(x,x')=\sum_{i=0}^{p-1}x^i(x')^{p-1-i}
$$
agrees with $(x-x')^{p-1}$ modulo $p$. This identity is valid with zero divisors. Replace $x$ by $x+T$ before using the binomial theorem and cancel the monic polynomial $x+T-x'$ before specializing $T=0$. Since $c\mid x-x'$ and $c^{p-1}\mid p$, the tensor $H$ is divisible by $c^{p-1}$ integrally.

For $y\in U$, contraction with the linear map $r\mapsto\mathrm{Tr}_{B/A}(r X y)$ on the second factor lands in $L$. Regular traces are integral over $S$ and therefore lie in $S$. The contraction gives exactly $pu y$, as can be checked on the basis $1,X,\ldots,X^{p-1}$ by the vanishing of off-diagonal traces. Thus $pu y\in c^{p-1}L$. The equality $p=\varepsilon c^{p-1}t_m$ and invertibility of $p$ in $A$ now prove $t_m U\subset L$.

For any $y\in U$ write $t_1 y=r^p+pz$ with $r,z\in L$. As $t_1=t_2^p$, integrality implies $r/t_2\in U$. After cancellation $y-(r/t_2)^p$ is divisible by $t_1^{p-1}$ in $U$. Frobenius surjectivity modulo $t_1$ improves to surjectivity modulo $p$ by the elementary finite lifting calculation. Hence the uniform completion is perfectoid. The theorem allows nonsplit equations over bases without cyclotomic roots.
