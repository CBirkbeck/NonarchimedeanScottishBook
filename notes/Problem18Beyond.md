# Problem 18 over nonuniform bases

Let $A$ be a complete Hausdorff Tate ring with connected affine scheme
$\operatorname{Spec} A$. Fix a geometric point $x$ with separably closed field,
a prime $p$ and a rank $d$. The image of $p$ in $A$ is unrestricted.
The plus ring $A^+$ can be any ring of integral elements.

## The finite étale site of pairs

Use the opposite category of finite étale $A$-algebras. Give each algebra $B$
its finite module topology and the integral closure of $A^+$ in $B$.
A family covers if its maps of adic spectra are jointly surjective.
[PairSite.cover_iff](../LocalPerfectoid/Questions/Q18/PairSite.lean) proves
that this is exactly the covering condition on the geometric fibre at $x$.

The space of valuations $\operatorname{Spa}(B,B^+)$ makes sense before we
know whether its rational sections form a sheaf. For a finite étale map of
these pairs the image on adic spectra is the inverse image, by support, of
the image on prime spectra. Every maximal ideal occurs as a support. If a
family covers all such supports, flatness lifts generalizations, so the family
covers all primes. The converse uses the same image formula. The comparison
with a single geometric fibre then follows from the conservativity theorem
for finite étale schemes on a connected base.

[PairSite.frame_tower](../LocalPerfectoid/Questions/Q18/PairFrames.lean)
takes abelian sheaves $L_n$ on this site, epimorphisms $L_{n+1}\to L_n$,
and individual additive isomorphism types
$$(L_n)_x\simeq (\mathbf Z/p^{n+1})^d.$$
It constructs a continuous integral monodromy representation. No compatible
bases are supplied. On any finite étale test, equivariant assignments of
germs on the geometric fibre correspond to sections. The key joint lifting
uses a pointed transitive Galois cover of a product of two tests. Thus the
finite Galois sets of frames represent the functors of bases of germs, with
the correct pullbacks and transition maps. For both the full frame tower and
the connected monodromy tower, perfectoidness of the **spectral completion**
is equivalent to the trace test on the original frame algebras.
The [original-stage theorem](../LocalPerfectoid/Questions/Q18/OriginalTrace.lean)
supplies these equivalences, so nilpotents in the stages need not be removed
in the input.

## Restriction from the small analytic étale site

For this step assume every finite étale pair over $(A,A^+)$, including the
identity, is sheafy for every presentation. This is proved for strongly
noetherian bases in
[PairSite.sheafyStages_of_strong](../LocalPerfectoid/Questions/Q18/PairRealize.lean).
In particular the result applies to nonreduced strongly noetherian affinoids.
The finite maps are topologically of finite type and their targets are
strongly noetherian, hence sheafy.

Huber's morphism comparison identifies maps between realized objects over
the base with the algebra maps. Every global finite étale pair occurs.
[PairSite.ambient](../LocalPerfectoid/Questions/Q18/PairPullback.lean)
proves that pullbacks of these objects remain pullbacks in the ambient adic
category. The algebraic tensor product is already complete by finite
projectivity. Its composite structure map is finite étale, so our sheafiness
hypothesis applies to this tensor product as well. Consequently compatible
families remain compatible on arbitrary analytic tests. Together with the
covering comparison this proves continuity of
[the inclusion](../LocalPerfectoid/Questions/Q18/PairRestriction.lean)
into the small analytic étale site. Restriction of sheaves is literal
precomposition.

[PairSite.analytic_tower](../LocalPerfectoid/Questions/Q18/PairTower.lean)
starts with an abelian sheaf system on this small analytic site whose
restriction has the fibre types above and epimorphic transitions. The resulting
covers and transitions are finite étale surjections of adic spaces.
The representing property here is on finite étale pair tests.

## Scope

These results remove stable uniformity from the finite étale site argument.
The unrestricted small-site input in
[the stably uniform theorem](../LocalPerfectoid/Questions/Q18/CompletedFrames.lean)
is stronger. For a general sheafy affinoid, the proof above does not deduce
sheafiness of every finite étale algebra or finite-site trivializations from
arbitrary analytic étale trivializations. Continuity of the inclusion alone
does not imply that restriction preserves epimorphisms. Nor does the original-stage
trace comparison imply that uniformization preserves the entire small étale
site.
