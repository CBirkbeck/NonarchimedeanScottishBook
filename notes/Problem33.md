# Problem 33. Sheafiness by an auxiliary perfectoid Tate ring

The Lean-verified answer to [Problem 33](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_33) is **yes**, including the nonanalytic points. It works more generally for $W(S)$ with the $(p,[x])$-adic topology, where $S$ is any perfect $\mathbf F_p$-algebra separated and complete for the $x$-adic topology. Zero divisors are allowed.

[WittSheaf.lean](../LocalPerfectoid/Questions/Q33/WittSheaf.lean) proves `LocalPerfectoid.ScottishBook.problem33_general` for perfect rings of characteristic $p$ and `problem33` for perfectoid pairs. [Solution.lean](../LocalPerfectoid/Questions/Q33/Solution.lean) supplies the element of the plus ring starting from an element of the Tate ring. Both statements use Tau Ceti's `IsSheafyRing`. Lean checks the equalizer and its topology on arbitrary rational covers. The higher cohomology observation and the check in §4 are mathematical arguments for review.

Give $p$ and an auxiliary Laurent variable $t$ weight one and $[x]$ weight at least one, adjoin compatible $p$-power roots of $p$ and $t$, and complete. The new ring is perfectoid Tate, with $t$ invertible. The ordinary pullback of a rational domain downstairs can have a denominator with no uniform lower bound upstairs. We impose an extra inequality $|t^N|\le |g|$ upstairs. Projection onto integral $p$-exponents and $t$-exponent zero is still a continuous retraction on these charts because a power of the ideal of definition belongs to the ideal of the rational datum. Quasi-compactness allows a common finite cutoff in each covering.

## 1. A split comparison for adic rings

Let $A$ be a complete separated adic ring, $I$ a finitely generated ideal of definition, $X=\operatorname{Spa}(A,A^+)$ for any ring of integral elements $A^+$. Suppose there is a continuous ring map $A\to C$ with $C$ a complete uniform sheafy Tate ring, taking $A$ into $C^\circ$. Suppose $t\in C$ is a topologically nilpotent unit, $I$ maps into $t C^\circ$, and there is an $A$-linear retraction $\lambda:C\to A$ such that for some integer $b\ge0$,

$$
\lambda(t^{m+b} C^\circ)\subset I^m \qquad (m\ge0).
$$

Then $X$ is sheafy. In fact for each finite rational cover of a rational subset its augmented rational Čech complex is a retract, as complexes of abelian groups, of an augmented rational Čech complex on $Y=\operatorname{Spa}(C,C^\circ)$.

Write a downstairs rational chart as
$$
U_i=\{|f_{ij}|\le |g_i|\ne0\ \forall j\},\qquad I^{r_i}\subseteq (g_i,f_{ij}:j).
$$
For any $N_i\ge r_i$ take the upstairs rational chart
$$
V_i=\{|f_{ij}|\le |g_i|,\quad |t^{N_i}|\le |g_i|\}.
$$
It is rational because $t$ is a unit. It maps to $U_i$. Given a nonempty finite index set $D$, write $U_D,V_D$ for the intersections and $G=\prod_{i\in D}g_i$. The algebraic localizations and rings of definition to complete are
$$
A[1/G],\quad A_D^0=A[f_{ij}/g_i]_{i\in D},
\qquad C[1/G],\quad C_D^0=C^\circ[f_{ij}/g_i,t^{N_i}/g_i]_{i\in D}.
$$
The notation on the right of each comma means the subring generated **inside the localization**. This formula follows by taking the product of the rational data with $g_i$ also included among their own numerators. The displayed rings define the topologies by $I^m A_D^0$ and $t^m C_D^0$. In particular the entire first localization need not be complete or separated in the algebraic $I$-adic topology.

The map of localizations is continuous in the forward direction. Localizing the module map $\lambda$ defines $\lambda_D:C[1/G]\to A[1/G]$, without any cancellation of zero divisors. It satisfies
$$
\lambda_D(t^{m+b} C_D^0)\subset I^m A_D^0 .
$$
Indeed, the $f_{ij}/g_i$ pull out of $\lambda_D$. A monomial with remaining factors $t^{m+b}c\prod_i(t^{N_i}/g_i)^{a_i}$, $c\in C^\circ$, maps into
$$
I^{m+\sum_i N_i a_i}/\prod_i g_i^{a_i}\subset I^m A_D^0,
$$
because $I^{N_i}/g_i\subset A_D^0$. Thus the maps extend to separated completions and split the additive groups of sections. For inclusions of index sets they commute with restriction, already on the algebraic localizations by functoriality of module localization and hence on the completions. No assumption about the exactness of completing modules is used.

For a finite cover $U_0=\bigcup_{i=1}^h U_i$ by ambient rational subsets, fix $N_0\ge r_0$. The $V_0\cap V_i$ cover $V_0$ if the remaining $N_i$ are sufficiently large. For any point of $V_0$ the restricted continuous valuation belongs to some $U_i$, so $|g_i|\ne0$. Continuity at zero and $t^N\to0$ imply $|t^N|<|g_i|$ eventually, **even for higher rank**. Now use quasi-compactness of $V_0$ and monotonicity in $N$. This also works for the empty cover when $U_0$ is empty.

Include index $0$ in every intersection throughout the augmented Čech complex. Downstairs this leaves all intersections unchanged. Upstairs it gives precisely the cover of $V_0$ just constructed. The comparison maps are maps of complexes whose composite is the identity downstairs. Consequently the sheaf equalizer descends, including its topology. Give the matching families the subspace topology from the product of the rings of sections. Apply the continuous forward maps componentwise, glue upstairs continuously and apply $\lambda_0$. This is a continuous inverse to restriction by the split identities and uniqueness upstairs. The inverse preserves ring operations by uniqueness downstairs. For the topological condition see [Wedhorn, Definition 8.26](https://arxiv.org/pdf/1910.05934v1#page=81). This suffices on the rational basis because rational subsets are quasi-compact and stable under finite intersections. If $Y$ also has vanishing higher cohomology of the structure sheaf on rationals, the same comparison and the Čech criterion give acyclicity on all downstairs rationals.

## 2. The weighted Witt algebra

Put $A=W(S)$ and $I=(p,[x])$. The zero ring is immediate, so assume $S\ne0$. Recall that for perfect $S$ each element of $A$ has a unique expansion $\sum_{n\ge0}p^n[a_n]$. The ring $A$ is complete and separated for $I$. Indeed $(p^k,[x]^k)$ is cofinal with the powers of $I$. On $A/p^k=W_k(S)$ the ideal $[x]^mW_k(S)$ in ordinary Witt coordinates consists of the vectors with $i$th coordinate divisible by $x^{mp^i}$ for $0\le i<k$. In particular it contains the kernel of reduction to $W_k(S/x^{mp^{k-1}})$ and lies in the kernel of reduction to $W_k(S/x^m)$. Thus these ideals induce the product topology and uniformity on the Witt coordinates. First completing in $[x]$ at each fixed $k$, then taking the inverse limit in $k$, gives the assertion.

Write $\Gamma=\mathbf Z[1/p]$ and define
$$
v(a)=\sup\{q\in\Gamma_{\ge0}:a\in x^q S\},\qquad v(0)=+\infty.
$$
The powers of $x$ use perfection of $S$. This function is finite away from zero by separatedness, $v(1)=0$, $v(a+b)\ge\min(v(a),v(b))$, $v(ab)\ge v(a)+v(b)$ and $v(a^p)=p v(a)$ by bijectivity of Frobenius. All arguments with a supremum may use smaller exponents.

Form the filtered union
$$
D=\varinjlim_m A[U_m,T_m^{\pm1}]/(U_m^{p^m}-p),
\qquad U_m\mapsto U_{m+1}^p,\quad T_m\mapsto T_{m+1}^p.
$$
Write $p^{1/p^m}=U_m$, $t^{1/p^m}=T_m$. Each transition is injective by the monic polynomial basis. As an $A$-module, $D$ is free on $p^r t^s$ for $r\in\Gamma\cap[0,1)$ and $s\in\Gamma$. Splitting the finitely many $A$-coefficients into Teichmüller digits gives a unique expansion
$$
z=\sum_{\alpha\in\Gamma_{\ge0},\ s\in\Gamma}
p^\alpha t^s [a_{\alpha,s}],\qquad
w(z)=\min_{\alpha,s}\big(\alpha+s+v(a_{\alpha,s})\big).
$$
Only finitely many $(\alpha\bmod1,s)$ occur, so the minimum exists for $z\ne0$. Put $w(0)=+\infty$.

The norm $\exp(-w)$ is nonarchimedean and submultiplicative. To check addition, work at fixed $(\alpha\bmod1,s)$ in order of increasing $\alpha$. Adding several Teichmüller digits of $v$-weight at least $h$ produces a digit and carries of $v$-weight at least $h$. Indeed factor $[x^q]$ from the sum for every nonnegative $q<h$ in $\Gamma$, using nonnegativity when $h\le0$. Higher slots only increase the $p$-weight. Thus carrying cannot decrease a common lower bound for total weights. Multiplication distributes into the displayed summands, where the bound follows from $v(ab)\ge v(a)+v(b)$, then uses the same addition argument. For any fixed slot only finitely many pairs enter this calculation. Negation is harmless since $w(-1)=0$. Multiplication by $p$ or $t$ increases weight exactly by one.

In fact $w(z^p)=p w(z)$. First truncate to a finite digit sum. Its $p$th power differs from
$$
\sum_{\alpha,s}p^{p\alpha}t^{ps}[a_{\alpha,s}^p]
$$
by terms of weight at least $1+p w(z)$, since all mixed multinomial coefficients are divisible by $p$. The displayed sum is already a digit expansion. Distinct pairs $(\alpha,s)$ go to distinct pairs $(p\alpha,ps)$, even if some fractional parts coalesce. Its minimum weight is exactly $p w(z)$. Truncations converge in this norm, so the identity holds in $D$ and in its completion $C$.

Since $t$ is a unit and acts by exact norm scaling, $C$ is a complete Tate ring. The $p$-power identity shows that the unit ball is exactly $C^\circ$, hence $C$ is uniform. Put $\varpi=t^{1/p}$. We have $\varpi^p=t\mid p$ in $C^\circ$, since $w(p/t)=0$. Frobenius
$$
C^\circ/\varpi\longrightarrow C^\circ/t
$$
is an isomorphism. Injectivity follows from the $p$-power identity. For surjectivity approximate any element of the unit ball modulo $t$ by a finite digit sum in the ball. Each term has nonnegative weight. Dividing both exponents by $p$ and taking the unique $p$th root in $S$ gives terms of nonnegative weight whose sum has the required $p$th power modulo $t$. Thus $C$ is perfectoid by [Scholze, *Étale cohomology of diamonds*, Definition 3.1](https://arxiv.org/pdf/1709.07343#page=14) and sheafy by [Theorem 3.18](https://arxiv.org/pdf/1709.07343#page=18). It is essential here to use the theorem for perfectoid **Tate rings**, as $p$ is not required to be a unit.

### Implementation of the weighted algebra

[RootBasis.lean](../LocalPerfectoid/Questions/Q33/RootBasis.lean) first constructs the algebraic tower $D_0$ of roots of $p$ without $t$. Its power basis is indexed by $r\in\Gamma\cap[0,1)$. Multiplying basis elements at $r$ and $s$ contributes a factor $p^{\lfloor r+s\rfloor}$ at the fractional part of $r+s$. When raising an element of level $m+1$ to the $p$th power, the pure terms with indices $j+p^m i$ for $i<p$ and fixed $j<p^m$ now contribute to the same basis element at level $m$. Their combined coefficient is $\sum_{i<p}p^i a_{j+p^m i}^p$. The separation estimate below controls exactly this step, including at $p=2$.

[Laurent.lean](../LocalPerfectoid/Questions/Q33/Laurent.lean) then uses all **real** exponents of $t$, by applying Problem 32's construction at index $-s$ to assign $t^s$ the norm $e^{-s}$. Each polynomial still has finite support in these exponents and division of an exponent by $p$ stays in the group. Each individual digit in $D_0$ has an exact $p$th root there. Truncation and the mixed-term bound give $\|a-b^p\|\le e^{-1}\|a\|$ for a suitable $b$ for every $a\in D_0$. The relative bound permits taking approximations at every Laurent exponent, including those with negative weight. [Tate.lean](../LocalPerfectoid/Questions/Q33/Tate.lean) deduces perfectoidness after completion.

### The norm calculation in Lean

For perfect characteristic-`p` coefficients `S` and `x ∈ S`, the quantity
`Weight.norm p x a` is the infimum of `exp(-m/p^n)` over all natural `m,n`
with `x^m ∣ a^(p^n)`. The inequalities for sums and products follow after
raising both tests to a common Frobenius power. Shifting the two indices
gives the exact `p`th power identity. By perfection, a strict inequality
with one of these test radii implies the associated divisibility. Thus
separatedness for the principal ideal suffices for definiteness, even if
`x` is a zero divisor. For any finite family whose norms are strictly below
`r > 0`, choose witnessing radii and retain the largest. The associated
root of a power of `x` divides every member of the family and has norm
strictly below `r`.

In `WittWeight` the norm is the supremum of the digit norms times
`exp(-i)`. A Witt vector has its first `n+1` Teichmüller digits divisible
by `c` exactly when it is in the ideal `([c],p^(n+1))`. Applying this to
a common small divisor proves the ultrametric inequality. Multiplication
by a single digit is estimated directly, followed by truncation modulo
`p^(n+1)` to bound each digit of a product. In `WittPrime` the stronger
separation inequality holds for all families `a : Fin p → W(S)`:

$$
e^{-i}\|a_i\|^p\leq\left\|\sum_{j=0}^{p-1}p^j a_j^p\right\|.
$$

The individual digit powers land in distinct slots `i+np`. Truncating
the inputs through the slot being tested leaves its digit unchanged.
The mixed terms have norm at most `exp(-1)` times the largest left side,
uniformly in the truncation. The largest left side therefore cannot
exceed the right side. Taking a single nonzero input at `i=0` gives
exact preservation of the `p`th power of the norm.

In `WittTopology`, the norm ball of strict radius `exp(-n)` is contained
in the `n`th power of `I=(p,[x])`, and that ideal power is contained in
the corresponding closed ball. Thus the norm gives the usual adic topology.
Tau Ceti supplies adic completeness of `W(S)` for `x`-adically complete
`S`. For every characteristic-`p` perfectoid Huber pair, the hypotheses
on `S=R⁺` hold for every topologically nilpotent `x` in `R`.

## 3. Projection and application

The basis coefficient of $p^0 t^0$ defines an $A$-linear retraction $D\to A$. In digit terms it retains exactly $s=0$ and $\alpha\in\mathbf N$, including all integral $p$-digits. If $w(z)\ge m+1$ then the retained digit with $\alpha=n<m$ has $v(a_{n,0})\ge m+1-n$, so it is divisible by $x^{m-n}$. The retained tail is divisible by $p^m$. Hence the projection lands in $I^m$. It extends to $\lambda:C\to A$ with the estimate of §1 for $b=1$, since $I^m$ is open and closed. Conversely $A\subset C^\circ$ and $I\subset t C^\circ$. This proves the hypotheses of §1.

In the book take $S=R^+$. Both $R$ and $R^+$ are perfect, the latter by integral closedness. The element $x$ lies in $R^+$ since a power belongs to this open subring. The subring is closed and bounded in $R$ by uniformity, so the ideals $x^mR^+$ give its original complete separated topology. Thus §1 applies, including to the canonical plus ring $A$ itself. For a topologically nilpotent nonunit the principal-ideal topology may differ from the original topology. Here [Complete.lean](../LocalPerfectoid/Questions/Q33/Complete.lean) instead uses completeness of the plus ring for the principal ideal directly, giving the same conclusion for the specified Witt topology. Acyclicity follows as well, for instance by [Kedlaya, *Notes on condensed mathematics*, Corollary 13.3.3](https://www.kskedlaya.org/condensed/sec_huber_local.html) applied to the perfectoid upstairs rational rings and the Čech argument of §1.

## 4. Check on the prior proof

[Liu, Theorem 1.1](https://arxiv.org/pdf/2411.03573v2#page=2) states the desired conclusion. The argument here avoids [Proposition 4.10 of that version](https://arxiv.org/pdf/2411.03573v2#page=10). That proposition would make the following chart a lens and hence classically $p$-complete by Proposition 4.7. This calculation explains why one must distinguish the two topologies on rational sections. Take $k=\widehat{\mathbf F_p((u))^{\mathrm{perf}}}$, $R=k\langle X^{1/p^\infty}\rangle$, $R^+=R^\circ$, $x=u$ and the rational datum $[X],[u]$ over $g=[X]^2+p$. Add $g$ among its own numerators if the convention requires the numerators alone to generate an open ideal. Indeed $([X],[u],g)$ contains $(p,[u])$. In the rational section ring upstairs with roots of $p$ adjoined, $e=[X]^2/g$ lies in the completed ring of definition and $e(1-e)=p([X]/g)^2$. The polynomial $h(e)=3e^2-2e^3$ satisfies
$$
h(e)-e=e(1-e)(2e-1),\qquad h(e)(1-h(e))=e^2(1-e)^2(3-2e)(1+2e).
$$
Thus iteration gives an idempotent $e'$ with $e'-e$ divisible by $p$, since the corrections after division by $p$ still converge in the chart topology. The element $1-e'$ is divisible by $p$ in the section ring because $1-e=p/g$, and idempotence puts it in every $p^n$. It is nonzero. Evaluation at $X=0$ and reduction of the coefficient valuation ring to $\mathbf F_p$, followed by the Witt lift and adjoining compatible roots of $p$, gives a continuous map of the chart into the completed field $\widehat{\mathbf Q_p(p^{1/p^\infty})}$. Indeed $g$ maps to $p$ and the other numerators to zero, so the ring of definition maps inside its valuation ring. The idempotent $1-e'$ goes to one. In particular the chart fails $p$-adic separatedness even if one uses separated completion for the rational topology. The argument of §§1–3 never requires rational sections to be $p$-adically complete.
