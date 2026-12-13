# Problem 20. An elementary route from one equation to simultaneous collisions

For a perfectoid Tate ring $R$ at $p$, put $S=R^\circ$.
The extra ring hypothesis in `ScottishTwenty.Collision.perfectoid_root_approximation`
is that some $k\ge0$ works for all $x,z\in S$ in the following assertion.

$$
\exists h\in S,\ d\ge 0,\qquad x^p+pz\mid h^d,\qquad (h-x)^{p^k}\in pS.
$$

This follows from the proposed Lemma 2 in [the research argument](Problem20.md).
Here $d$ may depend on $x,z$. Under this hypothesis Lean proves that radical ideals
have radical closures and that closed radical ideals are closed under sums. These
facts suffice for the simultaneous approximation of Lemma 5. In particular the
lattice argument needs neither a theorem identifying quotients as perfectoid nor a
representation of the closed ideals by closed primes.

## The bounded splitting argument

Choose a pseudouniformiser $t$ with $t^{p^2}\mid p$ and $t^{p^k}\mid p$ in $S$.
Write $\pi=t^p$. For $f\in S$ choose $x,z\in S$ with $f=x^p+pz$. The indicated
$h$ satisfies $h-x\in tS$ by power-root closure, hence $f-h^p\in t^pS$.
If $f$ belongs to a radical ideal $I$ of $R$, then $h\in I$, as does
$(f-h^p)/t^p$. Repeating $p$ times and adding with weights $1,t,\ldots,t^{p-1}$
gives a root in $I\cap S$ modulo $\pi^p$.

For radical $I,J$, suppose $b\in I\cap S$, $c\in J\cap S$ agree modulo $\pi^p$. Take such roots
$B,C$ respectively. Then $B-C\in\pi S$ and
$$
B^{p-1}C\in I\cap J,\qquad B^{p-1}C\equiv b\equiv c\pmod{\pi S}.
$$
Subtract this common element from $b,c$ and divide by $\pi$. Starting with any
bounded splitting of a sufficiently large multiple of $a\in(I+J)\cap S$, repeat
until $\pi^{p-1}a$ has a bounded splitting. At each step before the last,
the difference is divisible by $\pi^p$, as required. This uniform bound lets us
split successive differences of a rapidly converging sequence in $I+J$ into
convergent series in $I$ and $J$. Thus $I+J$ is closed if $I,J$ are closed.

For radicality let $a\in S$ with $a^p\in I+J$. Split $\pi^{p-1}a^p=b-c$ as above.
Taking approximate roots shows $t^{p-1}a-(B-C)\in t^pS$, so $a$ is within $tS$
of an element of $I+J$. Subtract it, divide by $t$ and repeat. The same argument
works for $a^p\in\overline{I+J}$ by first approximating $a^p$ modulo $\pi^p$.
It follows that $\overline{I+J}$ is radical. The one-ideal case also follows
directly from the root lifts.

Finally $a\in\overline{\sqrt I}\cap\overline{\sqrt J}$ implies
$a^2\in\overline{\sqrt{I\cap J}}$ by continuity of multiplication. Radicality
of this closure gives equality of the two sides for finite intersections.
The cut decomposition in [TwentyCollision.lean](../../LocalPerfectoid/TwentyCollision.lean)
now applies.

## Perfectoid quotients

Under the same hypothesis, `perfectoid_closed_radical_quotient` proves
$$R/\overline{\sqrt I}\ \text{is perfectoid for every ideal } I.$$
Set $J=\overline{\sqrt I}$. The image $B$ of $S$ in the quotient is open and
bounded. If $a^p-\pi^p b\in J$ for $a,b\in S$, take $u\in J\cap S$ whose
$p$-th power is congruent to that difference modulo $\pi^p S$.
Then $a-u\in\pi S$. This proves injectivity of Frobenius
$B/\pi\to B/\pi^p$ and surjectivity follows from the corresponding
root lifts in $S$. The complete Hausdorff quotient is therefore perfectoid.

## A case with no Fourier input

The approximation hypothesis is proved in Lean when each $(f,p)$ in $S$ is
principal, in particular when $S$ is Bézout. This gives the direct theorem
`perfectoid_quotient_of_principal_pairs`. Indeed, writing
$g=uf+vp$, $f=ga$, $p=gb$, take $e=ua$. Then
$ep=fub$ and $(e-1)f=-pva$. For $f=x^p+pz$, it follows that $f\mid ex^p$
and $p\mid(e-1)x^p$. Thus $h=ex$ works with $d=p$ and $k=1$. This argument also works for any $S$ in which such
an $e$ exists for each $f$. No cancellation is used.

## Scope

[TwentyAdvance.lean](../../LocalPerfectoid/TwentyAdvance.lean) implements this
argument. The general algebraic approximation hypothesis, the passage from
agreement on valued field points to the closure congruences for the input tuple,
and the remaining descent and comparison arguments in mixed characteristic
are separate obligations. This result does not establish Problem 20 in full.
