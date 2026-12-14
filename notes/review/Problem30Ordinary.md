# Ordinary Laurent exponents suffice for Problem 30

This is an alternative to the dense-exponent construction in §2 of the [annulus construction](Problem30.md). It reduces the analytic input to ordinary annuli, at the cost of extra generators for the coefficient field. The construction here is a mathematical argument. The criterion on the stalk at the end has been verified in Lean.

## Valuations and radii

Use $E=\mathbf Z$, a discretely valued coefficient field $K=k((\pi))$, $|\pi|=e^{-1}$, and $F=\mathbf F_2((\pi))$. Thus a typical scalar monomial is $\pi^d T^m$ with logarithmic norm $-d+sm$ at $s$. Fix $0<a<b$ with $a$ rational, with $b$ irrational. Choose strictly increasing rational approximations $r_i=h_i/L_i$ to $b$ from below, with $L_i>0$, $h_i\in\mathbf Z$ and
$$
 a<r_1,\qquad \sum_{i\ge1} L_i(b-r_i)<\infty .
$$
For instance, take $a=1$ and $b=2+\sum_{j\ge1}4^{-j!}$. Use the truncations through $j=i$ with $L_i=4^{i!}$. The scaled tails are bounded by $2\cdot4^{-i\cdot i!}$. The gaps in the base-four digits also prove irrationality. Choose irrational thresholds $r_i<s_i<r_{i+1}$.

For a compact subinterval $I\subseteq[a,b]$ write $R_I(n)$ for the ordinary restricted Laurent series ring over $K$ in $T$, with these endpoint norms, and $n$ unit variables $Y$. Only rational endpoints are needed for the noetherianity of the ordinary rings. For $l=h/L,r=j/L$, the map $K\langle Y,U,V\rangle\to R_{[l,r]}(n)$ sending $U$ to $\pi^jT^L$ and $V$ to $\pi^{-h}T^{-L}$ is bounded, and the target is generated as a module by $1,T,\ldots,T^{L-1}$. To see this, group the powers of $T$ by residue class modulo $L$, separating the nonnegative and negative multiples of $L$. The weight of the remaining bounded exponent changes the norm by at most a fixed factor. Thus the coefficient families lift to restricted series and the target is noetherian by the ordinary Tate algebra theorem. This also covers a rational singleton. It replaces the entire initial-packet division and gluing proof. At an irrational singleton, the ring $R_s(0)$ is a field by the unique leading term argument of the draft. At a rational cut $t=h/L$ use the derivative-free unit $T^L\pi^h$ or its inverse in the singleton quotient proof of §5.

## Coefficient derivations

For each $i$, use a separate set of independent indeterminates over $\mathbf F_2$. Let $k_i$ be the rational function field on the indeterminates for $i$, and $k$ the rational function field on their union. Define a derivation $D_i$ on $k_i[\pi^{\pm1},T^{\pm1}]$ fixing $\pi,T$. We will always have
$$
 D_i(k_i)\subset k_i[\pi^{\pm1},T],\qquad |D_i f|_{s_i}\le1\quad(f\in k_i).
$$
It suffices to assign to every indeterminate a derivative in this polynomial ring with norm at $s_i$ at most one. This follows by the ordinary rules for differentiating rational functions, since nonzero elements of $k_i$ have norm one. Since the $T$-degrees are nonnegative, these are contractions on every smaller radius too.

Start with indeterminates $u_{i,n}$ for all $n\ge0$, with
$$
               D_i u_{i,n}=\pi^{\lceil s_i n\rceil}T^n.
$$
In particular $w_i=u_{i,0}$ has derivative one. Recursively repeat the following step countably often. For every monomial $f$ in the indeterminates already defined at that index, and every integer $h$ and positive integer $L$, add the following fresh indeterminates whenever the respective inequality holds.

* If $h/L>s_i$, add $w$ with $D_i w=\pi^hT^L D_i f$.
* If $h/L<s_i$, add $w$ with
  $D_i w=\pi^{-h}T^{-L}(D_i f)_{\ge L}$.
  The subscript denotes truncation to $T$-degrees at least $L$.

In both cases the displayed derivative has nonnegative $T$-degrees, and its norm at $s_i$ is at most one. The recursion is consistent because every assignment only uses earlier symbols. Extend $D_i$ by zero on all other sets of indeterminates and on $Y$. The derivations commute for distinct indices since their coefficient sets are disjoint. No identity involving $D_i^2$ is needed. Every mixed derivative on the initial Laurent-polynomial algebra is supported in finitely many indices on each input.

Define the constrained algebra $A_I(n)$ and its finite-subset components exactly as in §3. All statements about closedness, mixed derivatives, freeness and the square map are unchanged. For density of restriction to a cut $t$ with $s_i<t$, use the graph lifts of $u_{i,n}\pi^{-\lceil s_i n\rceil}T^{-n}$.

## Surjectivity of the difference map

Let $[l,r]$ be split at a rational $t\in(l,r)$. Put $P=\{i:s_i<t\}$. For $i\in P$, choose positive integers $L'_i$ and integers $h'_i$ with $s_i<h'_i/L'_i<t$. For $i\notin P$, take the fixed $h_i,L_i$ above, changing the finitely many with $r_i\le t$ to ensure $t<h_i/L_i<s_i$ for all $i\notin P$. These choices give
$$
\begin{split}
 &\gamma=\inf\big(\{tL'_i-h'_i:i\in P\}\cup\{h_i-tL_i:i\notin P\}\big)>0,\\
 &C=\sum_{i\in P} (h'_i-aL'_i)+\sum_{i\notin P}(bL_i-h_i)<\infty.
\end{split}
$$
Positivity follows from finiteness of $P$ and convergence of $h_i/L_i$ to $b>t$.

Use the full graph lifts of the draft. As there, it suffices to prescribe one free component $J\subseteq P$ on the overlap, introducing errors only at proper subsets of $J$, with lifts bounded by a uniform constant times the norm of that component. After expanding the Laurent coefficients in $\pi$ and separating squares in $k$, the basic terms have the form
$$
 H=\pi^d c^2 T^mY^\nu\prod_{i\in S} f_i
$$
with $c\in k^\times$, $S$ finite and $f_i$ a monomial solely in the symbols for $i$. Indeed $f/g=fg/g^2$ in a rational function field, and one can group every monomial of $fg$ by index. All nonzero coefficients in $k$ have norm one. The crucial point is that there is only one factor per index, with arbitrary degree allowed.

When $m\ge0$, replace each $f_i$ for $i\in P\cap S$ by
$$
              \widehat f_i=f_i-\pi^{-h'_i}T^{-L'_i} w
$$
using its left replacement symbol. The derivative $D_i\widehat f_i$ vanishes exactly. The correction has norm at most $e^{-\gamma}$ at $t$, and at most $e^{h'_i-aL'_i}$ throughout the left interval. Thus the full graph lift of the modified term has norm at most $e^C|H|_t$ on the left, since the remaining derivatives are contractive there and $m\ge0$. Multiply by the full graph lift of $\prod_{i\in J}u_{i,0}$, namely $\prod_{i\in J}(u_{i,0}+\epsilon_i)$, of norm one. The free component $J$ on the overlap is the modified term. Other free components occur only at proper subsets of $J$.

When $m<0$, replace each $f_i$ for $i\notin P$, $i\in S$, by
$$
              \widehat f_i=f_i-\pi^{h_i}T^{L_i}w
$$
using its right replacement symbol. The correction again has norm at most $e^{-\gamma}$ at $t$, and at most $e^{bL_i-h_i}$ on the right. Moreover
$$
        D_i\widehat f_i=(D_i f_i)_{<L_i}.
$$
Its norm on the right is at most $e^{(b-s_i)L_i}\le e^{bL_i-h_i}$, because $D_i f_i$ has norm at most one at $s_i$. Every other first derivative is zero on this factor. Use the graph lift involving only the indices outside $P$, multiply by $\epsilon_J$, and place the result on the right. Its norm is at most $e^C|H|_t$ by submultiplicativity and $m<0$. On the overlap the sole free component $J$ is the modified term.

In both cases expand the difference between the desired term and the modified term. Every summand again has the displayed form, with norm at most $e^{-\gamma}|H|_t$, since it involves at least one correction. Iterating at the current sign of the exponent at each stage gives a uniformly converging geometric correction. The bounds are independent even of the number and degrees of symbols. Summing the lifts and correcting smaller subsets, exactly as in §4 of the draft, finishes this step.

## Quotient induction and the stalk

In §6 induct on $n$ only for nondegenerate compact intervals with rational left endpoint and with right endpoint rational or $b$. Every needed finite subdivision can have rational internal cuts. At a threshold or at $b$ the uniqueness of the leading Laurent exponent still holds, so the given Weierstrass argument works unchanged. All ordinary rings used for the noetherianity argument have rational endpoints. The overlap quotients and the flatness argument of §5 apply as before.

Let $A=A_{[a,b]}(0)$ with plus ring $A^\circ$. For the map $\rho:A\to R_b(0)$ take the empty component, and for $d_i$ take the singleton component for $\{i\}$, evaluated at $b$. These are continuous derivations over the same homomorphism into a complete valued field. For each $i$, choose integers $h,L$, $L>0$, with $s_i<h/L<b$. Put $a_n=\lceil s_i nL\rceil$ and
$$
 U_i=\pi^{-h}T^{-L}, \qquad
 z_i(n)=u_{i,nL}\pi^{-a_n}T^{-nL}+\epsilon_i .
$$
This is the full graph lift of the scalar monomial. We have $|\rho(U_i)|<1$, $d_j z_i(n)=\delta_{ij}$, and $\rho(z_i(n))\to0$. Further,
$$
 z_i(n+1)-z_i(n)=H_i(n)U_i^n,\qquad
 H_i(n)=\pi^{hn}
 \big(u_{i,(n+1)L}\pi^{-a_{n+1}}T^{-L}-u_{i,nL}\pi^{-a_n}\big).
$$
The two derivatives of the last difference cancel. Hence $H_i(n)$ belongs to the graph with only its empty component. Its norm is at most
$e^{1+(s_i-a)L-(h-s_iL)n}$, which tends to zero.

These are precisely the hypotheses of `ScottishThirty.nonnoetherian_stalk_of_derivations` in [ThirtyDual.lean](../../LocalPerfectoid/Questions/Q30/ThirtyDual.lean). The proof uses separate maps to dual numbers for individual derivations, so no universal property of the infinite algebra of formal infinitesimals is required. The criterion and its dependencies in `ThirtyEvaluation.lean` and `ThirtyStalk.lean` have been checked in Lean with only the three standard axioms. The construction of the graph algebra and the proof of its strong noetherianity in this note still require formalization.
