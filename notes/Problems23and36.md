# Problems 23 and 36. Endomorphisms of a completed algebraic closure

Let $p$ be prime, $F=\mathbf F_p((t))$, $K=\widehat{\overline F}$ and $E=\widehat{F^{\rm tame}}\subset K$. Give $K$ the extension of the absolute value of $F$, and use the additive valuation $v(t)=1$.

**Results.** There is an isometric automorphism $f$ of $K$ for which $f(t)$ is transcendental over $E$. This answers 23 negatively and disproves necessity in 36. For a continuous endomorphism the condition $f(t)$ algebraic over $E$ is sufficient. Without continuity there is even a nonsurjective endomorphism fixing $t$.

[The Lean statements](../LocalPerfectoid/Shared/TameMain.lean) are in the namespace `LocalPerfectoid.ScottishBook`. The formalisation constructs $K$ for every prime in [TameModel](../LocalPerfectoid/Shared/TameModel.lean). It proves that the closure of the field generated over $F$ by the algebraic constants and the prime-to-$p$ roots of $t$ equals the closure of the union of finite separable extensions of $F$ in $K$ with ramification index prime to $p$. The index in [TameIndex](../LocalPerfectoid/Shared/TameIndex.lean) is the relative index of the two multiplicative value groups. The residue field of $F$ is finite, hence perfect. [TameSeparable](../LocalPerfectoid/Shared/TameSeparable.lean) checks separability explicitly.

## 1. When is a continuous substitution onto?

Write $x=f(t)$ and $H=f(K)$. Continuity gives $0<|x|<1$. A unit $u$ of norm one satisfies $|f(u)|=1$, since $tu^{\pm n}$ is topologically nilpotent for every $n$. More generally $|a|<|b|$ implies $|f(a)|<|f(b)|$ by applying continuity to the powers of $a/b$. Thus $|f(a)|<|x|^n$ implies $|a|\le |t|^n$. This proves uniform continuity of the inverse on the image, so $H$ is complete, hence closed. It is algebraically closed since $K$ is.

The elements algebraic over $\mathbf F_p(t)$ are dense in $K$. Indeed, approximate the coefficients of a monic polynomial over $F$ by rational functions. Evaluating the approximating polynomials at a root of the original gives a product tending to zero, so some root approaches the chosen root. It follows that $H$ is the closure of the algebraic elements over $\mathbf F_p(x)$ in $K$. In particular $f$ is onto exactly when $t\in H$.

Here is an equivalent numerical criterion. For every $r>0$ there must exist a nonzero $P\in\mathbf F_p(x)[T]$ and $j>0$ such that

$$
 P(t+Y)=\sum c_i Y^i,\qquad |P(t)|<|c_j|r^j.
$$

A root within distance $<r$ gives the inequality by substitution. Conversely if all roots are at distance at least $r$, expansion into linear factors gives $|c_j|r^j\le |P(t)|$ for every $j$. See [TameRoot](../LocalPerfectoid/Shared/TameRoot.lean) and [TameImage](../LocalPerfectoid/Shared/TameImage.lean).

## 2. An automorphism escaping the tame field

Set $q_i=4^i+p^{-i}$, $s_0=t$, and

$$
 s_n=t+\sum_{i=1}^n t^{q_i},\qquad x=\lim_n s_n.
$$

The fractional powers use unique $p$-power roots. Since $|x|=|t|$, substitution defines an isometry from $F$ onto $\mathbf F_p((x))$. Extend this isometry to algebraic closures by uniqueness of the absolute value over a complete field, then pass to completions. This gives an isometric embedding $f:K\to K$ with $f(t)=x$.

**Transcendence.** Suppose $x$ is algebraic over $E$. Every $E$-automorphism of the algebraic closure of $E$ in $K$ fixes each $s_n$ by pure inseparability. It is isometric, hence fixes their limit. Thus $x^{p^r}\in E$ for some $r\ge0$. But $s_r^{p^r}\in E$ and

$$
 v(x^{p^r}-s_r^{p^r})=p^r q_{r+1}=p^r4^{r+1}+1/p\notin\mathbf Z_{(p)}.
$$

This contradicts the prime-to-$p$ denominator bound for $E$. The value group is unchanged by completion. See [TameEscape](../LocalPerfectoid/Shared/TameEscape.lean).

**Surjectivity.** For $n\ge1$ put

$$
 P_n(T)=T^{p^n}+\sum_{i=1}^n T^{p^n q_i}-x^{p^n}.
$$

We have $v(P_n(t))=p^n q_{n+1}$ and $v(P_n'(t))=p^n q_n-1$, since only the last monomial contributes to the derivative. For a split polynomial with nonzero derivative at $t$, some root $b$ satisfies $|t-b|\le|P(t)/P'(t)|$, by the logarithmic derivative formula. All the roots of $P_n$ belong to $H$. In particular there are $b_n\in H$ with

$$
 v(t-b_n)\ge p^n(q_{n+1}-q_n)+1\longrightarrow\infty.
$$

Thus $t\in H$. See [TameRecover](../LocalPerfectoid/Shared/TameRecover.lean) and [TameEmbed](../LocalPerfectoid/Shared/TameEmbed.lean).

## 3. Sufficiency by Frobenius descent

Suppose $x=f(t)$ is algebraic over $E$. Assume towards a contradiction that $t\notin H$. Choose $d>0$ with $|t-a|\ge d$ for all $a\in H$. Let $L$ be the closure of the field generated over $H$ by the roots of $t$ of order prime to $p$. It contains $E$.

**Separation.** We claim $t\notin L^p$. Every element before completion can be written as $P(z)/Q(z)$ for $P,Q\in H[T]$, $Q(z)\ne0$, where $z^e=t$ and $p\nmid e$. One can take a common multiple of the finitely many orders because $H$ contains all roots of unity. We have $|z-a|\ge d$ for $a\in H$. For $|a|\le1$ this follows from $d\le|t-a^e|\le|z-a|$, and for $|a|>1$ it follows from $d\le|t|<1$.

Apply the root bound of §2 at $z$ to $D(T)=T^e Q(T)^p-P(T)^p$. All its roots belong to $H$, and $D'(z)=e z^{e-1}Q(z)^p\ne0$. Hence

$$
 |t-(P(z)/Q(z))^p|\ge d |z|^{e-1}\ge d|t|.
$$

This uniform bound passes to $L$. See [TameSeparate](../LocalPerfectoid/Shared/TameSeparate.lean).

**Descent.** We have $E=E^p(t)$. Indeed $E^p$ is complete, so its finite extension $E^p(t)$ is closed. It contains the algebraic constants, and Bézout's identity for $e,p$ recovers $z$ from $z^p$ and $z^e=t$. Consequently $1,t,\ldots,t^{p-1}$ span $E$ over $E^p$. These same powers are independent over $L^p$, since $t\notin L^p$.

Take $y\in H$ with $y^p=x$ and write the monic minimal polynomial of $x$ as $P(X)=\sum a_j X^j$. Express $a_j=\sum_{i<p} b_{ij}^p t^i$ over $E$. Then

$$
 0=P(y^p)=\sum_{i<p} t^i\left(\sum_j b_{ij}y^j\right)^p.
$$

Independence implies each inner sum is zero. At least one of these polynomials is nonzero, giving $\deg_E y\le\deg_E x$. The reverse follows from $x=y^p$. Applying Frobenius to the coefficients of the minimal polynomial of $y$ therefore gives $P$. Iteration shows that every coefficient of $P$ lies in $\bigcap_n E^{p^n}$.

Every nonzero element of this intersection has valuation zero, since $\bigcap_n p^n\mathbf Z_{(p)}=0$. Thus the nonzero constant term of $P$ has norm one and dominates all the other terms at $x$. This contradicts $0<|x|<1$ and $P(x)=0$. See [TameBasis](../LocalPerfectoid/Shared/TameBasis.lean), [TameDescent](../LocalPerfectoid/Shared/TameDescent.lean) and [TameTrivial](../LocalPerfectoid/Shared/TameTrivial.lean).

## 4. Abstract field maps

The field $K$ is uncountable by completeness and the Baire category theorem. A transcendence basis over the countable field $\mathbf F_p(t)$ is therefore infinite. Map this basis injectively onto a proper subset of itself and extend the resulting embedding of rational function fields to an embedding of their algebraic closures. Its image misses any omitted basis element. This gives a nonsurjective endomorphism fixing $t$, necessarily discontinuous by §3. See [TameAbstract](../LocalPerfectoid/Shared/TameAbstract.lean).

The identity has the same value at $t$ as this proper embedding. Hence **no condition on $f(t)$ alone** characterises abstract automorphisms. There is a general criterion using more data. If $S$ is any transcendence basis over the prime field, then $f$ is onto exactly when $K$ is algebraic over $\mathbf F_p(f(S))$. Indeed the image of $f$ is itself algebraically closed and contains this field. The converse follows by applying the automorphism to algebraic relations.

[FieldQuestions](../LocalPerfectoid/Shared/FieldQuestions.lean) states the questions separately. [TameStatements](../LocalPerfectoid/Shared/TameStatements.lean) proves existence and uniqueness of the specified $E$ and checks the answers against those statements.
