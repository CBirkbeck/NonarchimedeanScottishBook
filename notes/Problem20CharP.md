# Problem 20 in characteristic $p$

**Theorem.** Let $A$ be a perfectoid Tate ring of characteristic $p$. Let $B$ be any integral $A$-algebra satisfying Swan's condition that whenever $x^3=y^2$ in $B$, there exists $z\in B$ with $z^2=x$ and $z^3=y$. Set
$$
 T=\{b\in B:b\text{ is integral over }A^\circ\}.
$$
For any pseudouniformizer $w\in A^\circ$, give $B$ the topology with zero-neighborhood basis $w^nT$. Then $B$ is uniform and its separated completion is a perfectoid Tate ring.

This includes the Swan seminormalization of any module-finite $A$-algebra $C$, since $A\to C\to B$ is integral. [TwentyQuestion.lean](../LocalPerfectoid/Questions/Q20/TwentyQuestion.lean) asks for this conclusion for every integral Swan-seminormal $C$-algebra. [TwentyMain.lean](../LocalPerfectoid/Questions/Q20/TwentyMain.lean) proves the stronger theorem directly. The proof requires neither an injection from $C$ nor finiteness of $B$.

## Algebraic proof

[TwentyAlgebra.lean](../LocalPerfectoid/Questions/Q20/TwentyAlgebra.lean) proves that $B$ is perfect. The zero ring is immediate. For nonzero $B$, the characteristic is $p$, and the Swan condition implies reducedness. Indeed, given $y^2=0$, take $z^2=0$, $z^3=y$, forcing $y=0$. Thus Frobenius is injective. Every residue field of $A$ is perfect since $A$ is perfect and elements of residue fields are fractions of images of elements of $A$. Every residue field of $B$ is algebraic over the corresponding one of $A$ by integrality, hence perfect as well.

We first show that if $u^2,u^3$ are $p$-th powers in $B$, so is $u$. Write $a^p=u^2$, $b^p=u^3$. Injectivity gives $a^3=b^2$, so choose $z$ with $z^2=a$, $z^3=b$. Then $z^p$ and $u$ have the same square and cube. They coincide by reducedness, using
$$
 (v-u)^3=4(v^3-u^3)-3(v+u)(v^2-u^2).
$$
Descending induction now shows that if all sufficiently large powers of $u$ are $p$-th powers, so is $u$. It suffices even that $u^{np+1}$ be a $p$-th power. Every $m\ge np^2$ is a nonnegative combination of $p$ and $np+1$, by using $m\bmod p$ copies of the latter.

Fix $x\in B$. Suppose the ideal $J=\{a\in B:a^p x\in B^p\}$ is proper, and take a minimal prime $\mathfrak q$ over $J$. Perfection of its residue field gives $s\notin\mathfrak q$ and $v\in B$ with $y=s^px-v^p\in\mathfrak q$. Since $\sqrt{JB_{\mathfrak q}}=\mathfrak qB_{\mathfrak q}$, there exist $t\notin\mathfrak q$ and $n\ge0$ with $ty^n\in J$. Write $z^p=(ty^n)^p x$. Then
$$
 \bigl(t^{np}(sz-ty^nv)\bigr)^p=(t^p y)^{np+1}.
$$
The previous argument gives $u^p=t^p y$, hence $(u+tv)^p=(ts)^p x$. This contradicts $ts\notin\mathfrak q$. Therefore $1\in J$, proving surjectivity.

## Uniformity and completion

The ring $T$ is perfect since any $p$-th root of an integral element is integral. [TwentyTopology.lean](../LocalPerfectoid/Questions/Q20/TwentyTopology.lean) clears denominators in integral equations to identify $B=T[1/w]$ and equips it with the localization topology. The image of $w$ in $T$ is regular since $T\subset B$ and $w$ is invertible in $B$. Perfection implies $w^p\mid a^p\Rightarrow w\mid a$ in $T$, by taking the unique $p$-th root of the quotient. This divisibility criterion gives uniformity. Frobenius $T/w\to T/w^p$ is bijective by the same criterion and perfection. The [completion lemma](../LocalPerfectoid/Shared/PerfectPolyCompletion.lean) transfers the criterion to the completed ring of definition by approximation modulo $w^p$, proving perfectoidness.

The Lean theorem `LocalPerfectoid.ScottishBook.problem20_charP` uses only `propext`, `Classical.choice` and `Quot.sound`. This proof concerns the specified uniform topology in characteristic $p$. The general mixed-characteristic argument is separate.
