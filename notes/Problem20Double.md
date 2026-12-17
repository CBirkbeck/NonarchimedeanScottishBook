# When the two completions differ in Problem 20

The [question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_20)
specifies a finite algebra $C$ and its Swan seminormalization $S$.
It leaves the topology on an infinite $S$ unspecified. Here we use the
**module topology** over the original Tate base $A$, the finest topology
making addition and scalar multiplication continuous.

For every prime $p$, in characteristic $p$ and in mixed characteristic,
there exists a complete Hausdorff perfectoid Tate ring $A$ at $p$ and a
reduced finite free $A$-algebra $C$ of rank two with the following properties.

* $S$ is infinitely generated as an $A$-module. Its module topology makes it a
  Hausdorff topological ring.
* Neither $S$ nor its separated completion is first countable. In
  particular the ordinary completion is not a Huber ring.
* The uniform completion of the same $S$ is perfectoid.

The Lean theorems are `ScottishTwenty.Ordinary.module_failure_charP` and
`module_failure_charZero` in [OrdinaryExample](../LocalPerfectoid/Questions/Q20/OrdinaryExample.lean).
[ModuleFailure](../LocalPerfectoid/Questions/Q20/SwanModule.lean) uses the
actual `SwanObject.ring C` and Mathlib's `moduleTopology` and `UniformSpace.Completion`.
The example leaves open the separate question for infinite Swan algebras
whose module topology already makes them Tate rings in mixed characteristic.
The [finite Swan theorem](Problem20Fibres.md) requires finiteness of
$S$ itself. The [uniform completion theorem](review/Problem20.md#43-the-unconditional-lean-theorem)
has no such requirement.

## The finite algebra

Let $K$ be a complete ultrametric perfectoid field and choose
$0<|\pi|<1$. Take $A$ to be the bounded sequences in $K$ with
supremum norm. This is perfectoid by
[SequenceBase](../LocalPerfectoid/Questions/Q20/SequenceBase.lean).
Let $d_i=\pi^i$ for $i\ge0$ and set $J=dA$. Write
$$D(I)=\{(a,b)\in A^2:a-b\in I\},\qquad C=D(J),\qquad S=D(\sqrt J).$$
Every coordinate of $d$ is nonzero. Thus $1$ and $(d,0)$ are an
$A$-basis of $C$. Both rings are reduced as subrings of $A^2$.

The [radical double](../LocalPerfectoid/Questions/Q20/DoubleRadical.lean)
is the Swan seminormalization. Indeed $A$ is Swan and $A/\sqrt J$ is
reduced, so the simultaneous square and cube roots on the two branches
agree modulo $\sqrt J$. The inclusion $C\to S$ is integral since $A^2$
is finite over $A$. For $(a,b)\in S$, a positive power of $(a-b,0)$
belongs to $C$. At any prime of $C$, either this power vanishes and
the element has value $b$ on the reduced fibre, or it is invertible
there and the element has value $a$. This proves subintegrality and
gives the canonical $A$-algebra isomorphism with the Swan object.

## The module topology

Both projections to $A$ are continuous by linearity, hence the topology
is Hausdorff. For $x,y\in S$, with coordinates numbered 1 and 2 and
diagonal embedding $j$, one has
$$xy=x_1y+y_2x-j(x_1y_2).$$
This proves joint continuity of multiplication by the defining properties
of the module topology. See [DoubleModule](../LocalPerfectoid/Questions/Q20/DoubleModule.lean).

Suppose there were a decreasing countable neighbourhood basis at zero.
For $n\ge0$ define $a_n(i)=\pi^{i/(n+1)}$ if $n+1$ divides $i$, and
$0$ otherwise. Its $(n+1)$-st power belongs to $J$, so $x_n=(a_n,0)$
lies in $S$. By continuity of the action, there are $c_n\ge0$ such
that $\pi^{c_n}x_n\to0$, using the constant sequence $\pi$ in $A$.

Choose $k_n\ge c_n$ with $i_n=(n+1)k_n$ strictly increasing. Put
$w(i_n)=\pi^{-c_n-k_n}$ and $w(i)=0$ elsewhere. Although $w$ can be
unbounded, the coordinatewise product $wz$ belongs to $A$ for every
$z\in\sqrt J$. Indeed write $z^m=db$ with $m>0$ and $b\in A$. For
$n\ge 2m$,
$$
|w(i_n)z(i_n)|^m
 =|\pi|^{(n+1)k_n-m(c_n+k_n)}|b(i_n)|\le\|b\|.
$$
The finitely many other values are bounded. Thus $F(x)=w(x_1-x_2)$
is an $A$-linear map $S\to A$, automatically continuous in the module
topology. But $F(\pi^{c_n}x_n)(i_n)=1$ for every $n$, a contradiction.
See [SequenceWeight](../LocalPerfectoid/Questions/Q20/SequenceWeight.lean)
and [SlowDouble](../LocalPerfectoid/Questions/Q20/SlowDouble.lean).

The completion map induces the original topology. First countability of
the completion would imply first countability of $S$. Every Huber ring
is first countable by the powers of an ideal of definition. A finite
$A$-module algebra with its module topology would be Tate. This proves
both the infinite generation and the failure of the Huber condition.
