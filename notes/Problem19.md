# Problem 19. The Laurent overlap for a general Huber ring

**Partial result.** Fix a Huber ring $A$, a pair of definition $(A_0,I)$ and $f\in A$. On the two Laurent charts $|f|\leq 1$ and $|f|\geq 1$, the difference of restrictions

$$
 A\langle f\rangle\oplus A\langle 1/f\rangle
 \longrightarrow A\langle f,1/f\rangle,\qquad
 (a,b)\longmapsto a|_{12}-b|_{12}
$$

is surjective. The brackets denote separated completions for the localization topologies. This holds without assuming that $A$ is Tate, noetherian, uniform or sheafy. See `ScottishNineteen.laurent_surjective` in [NineteenLaurent.lean](../LocalPerfectoid/NineteenLaurent.lean).

## Proof

Before completion the second chart and the intersection both have underlying ring $A[1/f]$. The map from the second chart to the intersection is therefore bijective on elements, so the difference is surjective. The two topologies on $A[1/f]$ can differ. To pass to completions we prove that the **difference** is open.

The basic additive neighbourhoods on the intersection are $I^k A_0[f,1/f]$, with images in $A[1/f]$ understood. Splitting a Laurent polynomial into its nonnegative and negative powers writes each element of this neighbourhood as a difference of elements from $I^k A_0[f]$ and $I^k A_0[1/f]$. This is the decomposition formalized in [NilSheafyExact.lean](../LocalPerfectoid/NilSheafyExact.lean). Given basic neighbourhoods of depths $m,n$ on the two charts, choose $k=\max(m,n)$. The image of their product contains the whole depth-$k$ neighbourhood on the intersection.

An open continuous additive surjection with a countable basis of open subgroups at zero in the source induces a surjection on separated completions. Applying this to the difference and projecting the completed product onto each completed chart gives the claim. Agreement with the required restriction maps follows by density.

## Scope

This proves vanishing in degree one for the two-chart Laurent Čech complex. When the structure presheaf is a sheaf, the equalizer condition also gives exactness in degree zero. The extension to general rational covers, higher sheaf cohomology and effective descent for finite projective modules remain outside this proof.
