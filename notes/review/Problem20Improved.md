# Problem 20 over absolutely integrally closed bases

Let $A$ be a complete Hausdorff perfectoid Tate ring at a prime $p$, in
either characteristic, and suppose that every monic polynomial over $A$
splits. Zero divisors are allowed. Put $S=A^\circ$.

**Theorem.** For every integral Swan-seminormal $A$-algebra $B$, the uniform
completion of $B$ is perfectoid. In particular this covers the Swan
seminormalization of any finite $A$-algebra. The topology on $B$ has
neighbourhoods $\pi^nT$, where $T$ is the integral closure of $S$ in $B$
and $\pi$ is any pseudouniformiser in $S$.

[TwentyImproved.lean](../../LocalPerfectoid/TwentyImproved.lean) proves this
as **perfectoid_of_aic**. There is no condition on the extension beyond
integrality and the square-cube condition. For a monic polynomial over $S$,
any root in $A$ lies in $S$ by integral closedness. Thus $S$ itself is
absolutely integrally closed. For $b\in T$ factor a monic equation over
$S$ and evaluate it at $b$ to obtain the required split equation. For
$f=x^p+pz$ in $S$, choose $y$ with $y^p=f$. Then $(y-x)^p\in pS$ by the
binomial formula. These two observations give all the inputs to the
[split theorem](Problem20Split.md). In particular, for already split
extensions, surjectivity of the $p$-th power map on $A$ suffices.

## A different criterion on reduced principal quotients

Suppose $v\in S$ is a unit in $A$ and $v^pS=pS$. For each $f\in S$ consider
the **image** of $S$ in $A/\sqrt{fA}$. Assume this image contains every
element of that quotient whose $p$-th power lies in the image. Then every
integral Swan-seminormal extension with the split equations of the preceding
note has perfectoid uniform completion.

Indeed write $f=x^p+pz$. In the reduced quotient the $p$-th power of $x/v$
is the image of $-(p/v^p)z$. Choose $b\in S$ representing $x/v$ there and
put $t=x-vb$. Then $t^p=f+pu$ for some $u\in S$, and $t^d=fc$ in $A$
for some $d$. Although $c$ may be unbounded, $p^n c\in S$ for large $n$.
Replacing $d$ by $d+p$ replaces $c$ by $ct^p=t^d+puc$, decreasing the
required $n$ by one. This produces $f\mid t^m$ **in $S$** for some $m$,
with $(t-x)^p\in pS$. No cancellation of $f$ is needed.
See [TwentyImprovedQuotients.lean](../../LocalPerfectoid/TwentyImprovedQuotients.lean).

These results leave open the unrestricted case, where neither absolute
integral closedness nor a choice of bounded lifts from reduced principal
quotients is given.
