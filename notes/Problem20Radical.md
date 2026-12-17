# Radical ideals of a complete Hausdorff perfectoid Tate ring are idempotent

Theorem [ScottishTwenty.radical_squares](../LocalPerfectoid/Questions/Q20/RadicalIdempotent.lean). For every x in a complete Hausdorff
perfectoid Tate ring A at p, there are y,z in the algebraic radical of (x)
and a,b in A with x=y²a+z²b. Thus every radical ideal J satisfies J=J²
algebraically. No closedness or finiteness assumption is needed.

## Inputs

Scale x by a unit so x belongs to S=A°. Take d₀,d₁,… in S with d₀ a
unit multiple of p and dᵢ₊₁ᵖ=dᵢ by Kummer.data_of_perfectoid. Choose a
pseudouniformizer π with compatible p-power roots in S and dividing d₁
in S. Use PseudoUniformizerRoots.nonempty.
Its parameter π satisfies πᵖ | p, and d₁ᵖ is associated to p. Root
closure of S gives π | d₁ since π is invertible in A.

Fix 0<r<1 and use the power-multiplicative norm normalized by π at r
on A and every rational section ring, including empty charts. Norms
are suprema over continuous multiplicative seminorms v bounded by one
on power-bounded elements and normalized by v(π)=r. Write |f| for v(f).
Restrictions are contractions. Normalized points on rational charts
restrict to normalized points of the original ring, and those satisfying
the rational inequalities extend by the universal property. Thus norms
are maxima on a binary Laurent cover. We only use real-valued points for
norm estimates. The rational section rings are those of the full adic
spectrum, with no rank-one restriction.

Rational and iterated rational sections are complete Hausdorff perfectoid
Tate rings. Laurent cuts are exact and every overlap section c splits as
a difference with both norms ≤ r^(−2) ‖c‖. These are the bounds of
Q20.LaurentExact and Q20.LaurentTransfer (Shell.norm_cut), applied with
the image of the same π. A cut at |f|=r^n is a Laurent cut on f/π^n.

## Weighted roots with arbitrary cutoffs

Fix a p-power C≥32 and put D=C. For N=C D^m with m≥0 we construct U_N in S
such that simultaneously at every normalized point

    |U_N| ≤ |x|^(1/C + 1/(2N)),
    |U_N| = |x|^(1/C + 1/N) if |x| ≥ r^N.                      (1)

Take a sufficiently large p-power Q divisible by N, for instance Q>4(N+1)². Write β=Q/(Q+1).
Starting with x₀=x take N+1 decompositions in S

    xᵢ = zᵢ^Q + π xᵢ₊₁,    zᵢ^(Q+1) ∈ xᵢ S,    0 ≤ i ≤ N,

using Q20.Unscaled (Fourier.Deep.unscaled) since π divides d₁. Set

    H = Σ_{i=0}^N (π^(1/Q))^i zᵢ,     U_N = H^(Q/C + Q/N).

Induction gives |π^i xᵢ|≤|x|^(β^i) since
|π^i zᵢ^Q|≤r^{i(1−β)} |π^i xᵢ|^β. Thus the Qth powers of the summands of
H are bounded by |x|^γ where γ=β^(N+1). In particular |H|^Q≤|x|^γ.
Every cross term in H^Q has coefficient divisible by p and size at most
|p| |x|^γ≤r |x|^γ. The pure powers sum to x−π^(N+1) x_{N+1}. If
|x|≥r^N then both errors are strictly smaller than |x| since
1−γ≤(N+1)/(Q+1)<1/(4N), giving |H|^Q=|x|. Finally
γ(1/C+1/N)≥1/C+1/(2N), proving (1). We never cancel p, including when
p vanishes or is a zero divisor.

## Two functions with a common lower bound

The Lean proof uses convergence as Q grows in [WeightedSlope](../LocalPerfectoid/Questions/Q20/WeightedSlope.lean).

Let q_m=C D^m and form two convergent sums

    y=Σ_{m even} π^m U_{q_m},       z=Σ_{m odd} π^m U_{q_m}.

For M=max(|y|,|z|) we have

    r |x|^(2/C) ≤ M ≤ |x|^(1/C).                                 (2)

The upper bound follows from (1) and settles the claim at |x|=0.
Otherwise write |x|=r^t with t≥0 and take m least with t≤q_m.
The mth term has magnitude r^(t/C+m+t/q_m). Later terms of the same
parity are strictly smaller, since t/q_m≤1. Earlier terms i≤m−2 also
have smaller magnitude since t>q_{m−1} implies

    i+t/(2q_i) > i+D^(m−1−i)/2 ≥ m+1

by D≥8. Hence the mth term determines the magnitude of its sum.
Finally m+t/q_m≤1+t/C, since m≤D^(m−1)<t/C for m≥1, and m=0 is
immediate. This proves (2).

## Extension by zero

Define E_n={|x|≥r^(Cn)}, I_n={|x|≤r^(Cn)}, F_n=E_n∩I_n. A compatible
system of sections h_n on E_n with norm tending to zero on deep shells
S_i=I_i∩E_{i+1} extends globally with norms tending to zero on I_n.
Indeed, let δ_n be the supremum of the norms on S_i for i≥n.
The mismatch of h_n and 0 on E_n and I_n has norm ≤δ_n on F_n.
Split the mismatch and glue to get H_n in A agreeing with h_n up to
r^(−2) δ_n on E_n and of norm ≤r^(−2) δ_n on I_n. For k≥n compare
H_k,H_n on E_n, I_k and the finitely many shells in E_k∩I_n. The norm
of their difference is ≤r^(−2)δ_n. The limit H has the required
restrictions and ‖H‖ on I_n at most r^(−2)δ_n.

Apply this to h_n=y^(C+1)/x on E_n, bounded by |x|^(1/C) by (2).
Then xH=y^(C+1), by equality on all E_n and decay on I_n. Thus y∈√(x)
algebraically. The same holds for z. In fact this proves a∈√(x)
whenever |a|≤K |x|^δ on normalized points for some δ>0 and K>0,
using any integer e with δ e>1 in place of C+1.

### Exact divisibility from pointwise estimates

Let A be a complete Hausdorff perfectoid Tate ring and fix a pseudouniformizer π with normalized value c strictly between zero and one. If every normalized continuous nonarchimedean multiplicative seminorm v bounded by one on A° satisfies

    v(y)^C ≤ K v(d)

for a single positive integer C and nonnegative real K, then y^(C+1) belongs to the principal ideal (d). Neither d nor y needs to be power bounded.

In `Regions.extend_zero_power_mul`, use the existing canonical Laurent shells at exponents C(i+1). On the closed reduced quotient by the closure of √(d), norm detection on points makes y zero. On each shell d is invertible. The quotient of y^(C+1) by d has norm at most K times the norm of y there, by evaluating at normalized points of that shell. The C-th power of the norm of y is at most K times the norm of d, which tends to zero along the shells. These quotients glue because their products with the invertible d agree. The theorem `BaseCuts.glue_zero` extends this matching family by zero. Detection on the shells and the closed quotient gives dH = y^(C+1) in A. The empty shells and zero quotient need no exceptions, since norm detection with a nonnegative upper bound includes zero rings.

Conversely, membership in √(d) gives such a bound by scaling the multiplier into A°. This is the equivalence `Regions.radical_iff_power_estimate`. Even an estimate v(y) ≤ K v(d)^δ with any fixed positive real δ suffices. Choose C with Cδ > 1 and use a uniform bound on v(d) to absorb the extra factor v(d)^(Cδ−1).

## Local Bézout solutions

On S_i the bound M≥r^(2i+3) follows from (2). Make the single Laurent
cut |y|≤r^(2i+4) against |y|≥r^(2i+4). On the inner chart z is a unit
with |1/z|≤r^(−2i−3), since |z|≥r^(2i+3) at every normalized point.
For example the Laurent cut on z at r^(2i+4) has zero inner ring by
detection on normalized points, so the whole chart equals its outer
piece and z is invertible there. On the outer chart y is a unit with
|1/y|≤r^(−2i−4). Thus initial solutions of y²a+z²b=x are (0,x/z²)
and (x/y²,0). On their overlap the difference is

    W (−x/(y²z²)),        W=(z²,−y²).

The scalar has norm ≤ r^((C−8)i−16). Split the scalar, adjust the
solutions by the resulting multiples of W and glue on S_i. Since
‖W‖≤1 this gives a solution P_i with ‖P_i‖≤r^((C−8)i−18).

On F_i for i≥1 the difference P_{i−1}−P_i has the form W μ_i for a
unique scalar section μ_i. Indeed divide the second component by −y²
or the first by z² on the same Laurent cut, which agrees on overlaps
by the syzygy. We have

    ‖μ_i‖ ≤ r^((C−8)(i−1)−18−4i−8) = r^((C−12)i−C−18).

## Simultaneous corrections

Split μ_i=A_i−B_i with A_i on E_i, B_i on I_i, and both norms at most
r^((C−12)i−C−20), tending to zero. Replace P_i on S_i by

    P'_i = P_i − W (Σ_{k>i} A_k + Σ_{1≤k≤i} B_k).

All terms restrict to S_i, and the infinite tail converges. The new
solutions agree on F_i since the difference of the two scalar corrections
for i−1 and i is exactly A_i−B_i. Their norms tend to zero since the
parenthesized scalars stay bounded and ‖W‖≤r^(2i) on S_i by (2).
Gluing S₀,…,S_{n−1} by successive Laurent cuts gives compatible
solutions on E_n for n≥1. Extend by zero componentwise as above,
obtaining a,b in A. We have x=y²a+z²b on each E_n, and on I_n both
sides tend uniformly to zero. Hence the equality holds in A.

### Lean indexing

In [PairDecay](../LocalPerfectoid/Questions/Q20/PairDecay.lean), the edge
indexed by i is F_{i+1}. The zeroth shell is the entire outer chart,
since x is power bounded. On shell i, C≥32 gives the simpler bound
r^(24i−18) on both coefficients. The scalar on the next edge is bounded
by r^(20i−26). In [BoundedCorrection](../LocalPerfectoid/Questions/Q20/BoundedCorrection.lean)
the split corrections converge separately on each shell with one common
bound. [GlobalBezout](../LocalPerfectoid/Questions/Q20/GlobalBezout.lean)
applies these estimates to the actual Laurent restrictions.

## Consequences

Every ideal J=√J satisfies J=J². In particular for a homomorphism from
A to any discrete valuation ring and the inverse image J of its maximal
ideal, the image of J belongs to every power of that maximal ideal,
hence vanishes. This rules out all DVR arcs, including residue extensions
of arbitrary size. A noetherian quotient of A has every maximal ideal
idempotent, hence zero after localization by Nakayama, and is a finite
product of fields.

### Algebraic idempotence of all radical ideals

Let \(A\) be a complete Hausdorff perfectoid Tate ring. For \(d\in A\), choose a pseudo-uniformizer \(w\) and \(n\) such that \(x=w^n d\) is power bounded. Apply `two_slopes_nat` to \(x\), choosing the normalization \(v(\pi)=1/2\) for its returned parameter. This gives \(y,t\in A\) and \(C\ge32\) satisfying
\[
  2^{-C}v(x)^2\le \max(v(y),v(t))^C\le v(x).
\]
The upper bound and `extend_zero_power` give \(y^{C+1},t^{C+1}\in (x)=(d)\). Both bounds together give \(x=y^2b+t^2e\) by `global_bezout`. Multiplying the coefficients by \(w^{-n}\) proves `ScottishTwenty.radical_squares`, including for zero divisors.

Whenever \(d\in J\) and \(J\) is radical, both squares lie in \(J^2\). Thus \(J^2=J\) without any closedness assumption. Applying this to an intersection gives \(IJ=I\cap J\) for radical \(I,J\), and every positive power of a radical ideal equals that ideal.

The algebraic consequences in `RadicalConsequences` now apply unconditionally. For any ring map to a noetherian ring, \(f(x)^2\) divides \(f(x)\) in the target. For a local noetherian target the inverse image of its maximal ideal equals the kernel. This includes DVRs and requires no continuity. Every noetherian quotient is a finite product of fields.

## Swan seminormality of every reduced quotient

[RadicalSwan](../LocalPerfectoid/Questions/Q20/RadicalSwan.lean)
works over any complete Hausdorff perfectoid Tate ring A and any radical
ideal J. Given b,e in A with d=b³−e² in J, we find X in A satisfying

    X²−b, X³−e ∈ √(d).

In particular the images of b,e in A/J have a simultaneous root.
Scaling b by a squared unit and e by the cube of the same unit lets
us take both power bounded. We undo the scaling at the end.

Use the two functions y,t above for d with C≥256. On shell i we have
‖d‖≤r^(256i). We construct xᵢ of norm at most one satisfying

    max(‖xᵢ²−b‖, ‖xᵢ³−e‖) ≤ r^(36i).

At i=0 use zero. Otherwise make a Laurent cut on b at r^(80i).
On the small side use zero, since ‖e‖≤r^(120i) there. On the large
side use e/b. Its square differs from b by at most r^(96i).
The jump on the overlap has norm at most r^(40i), so a Laurent
splitting corrects each candidate by at most r^(40i−2). The corrected
square error is bounded by r^(36i) times the maximum of one and the
norm of the corrected root. Power multiplicativity then forces this
norm to be at most one. The equation for the cube follows by bounding
bxᵢ−e and xᵢ(xᵢ²−b). See
[ApproxCusp](../LocalPerfectoid/Questions/Q20/ApproxCusp.lean).

### Matching the roots without losing the rate

The identity

    (u−v)⁴ = 4(u−v)(u³−v³) − 3(u²−v²)²

implies that if both differences of powers have norm at most δ≤1
then ‖u−v‖⁴≤δ. Indeed ‖u−v‖>1 would be impossible by the same
identity. This works in all residue characteristics. Thus consecutive
roots differ on their common edge by at most r^(9i).

On this edge the same Bézout estimate as above expresses the difference
as y²uᵢ+t²vᵢ, with both coefficients bounded by r^(9i−8i−18)=r^(i−18).
The two sequences of coefficients tend to zero. Take uniformly bounded
primitives on the shells separately, as in
[CuspCorrection](../LocalPerfectoid/Questions/Q20/CuspCorrection.lean).
Subtract their multiples by y² and t² from the roots. Since ‖y‖,‖t‖≤r^i
on shell i, the corrected roots match and both residuals are bounded
by K r^i for some fixed K. This rate is what makes algebraic radical
membership possible.

### The closed fibre and the algebraic quotient

On the quotient by the closure of √(d) there is an exact simultaneous
root by perfectoidness of this quotient. Lift it to w in A. Both errors
of w tend to zero on the shells by approximation by elements in √(d).
Hence the corrected roots minus w tend to zero by the fourth-power
identity. Glue these differences by zero and add w to obtain X.
Each residual f of X vanishes on the closed quotient and satisfies
‖f‖≤K r^i on the shells. The quotients f^(C+1)/d are bounded by
K^(C+1) r^(i−C), so they glue by zero. Thus f^(C+1) is divisible by
d in A. See [ShellRadical](../LocalPerfectoid/Questions/Q20/ShellRadical.lean).

### Sums of radical ideals

For radical I,J, suppose x²,x³ lie in I+J. In A/(I∩J), take
the J-components of both expressions. They agree with x²,x³ modulo
I and with zero modulo J. Hence they satisfy the square-cube relation.
A common root is x modulo I and zero modulo J, by uniqueness in reduced
rings. This gives x in I+J. Descending from sufficiently high powers of
x proves that I+J is radical. Thus the ordinary sums and intersections
of radical ideals form a distributive lattice. This gives simultaneous
lifting of compatible residues, including for ideals which are not
comaximal. See [RadicalSum](../LocalPerfectoid/Questions/Q20/RadicalSum.lean).
