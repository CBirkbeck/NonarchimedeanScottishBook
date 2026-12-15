module

public import LocalPerfectoid.Questions.Q09.LaurentDescent
public import LocalPerfectoid.Questions.Q09.PerfectRetract
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.LaurentCover.Uniform

/-!
# Finite étale base change of strict binary cuts

A finite projective dual basis transports exactness. With finite module topologies,
completeness and open mapping then recover strictness.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Laurent
open TauCeti.Huber Topology TensorProduct ScottishThirty.Patching TauCeti.ValuationSpectrum
open TauCeti.Huber.PairOfDefinition

variable {A D B C E : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A D] [Algebra A B] [Algebra A C] [Algebra A E]
    (R : Type) [CommRing R] [Algebra A R]

/-- Restrict the base, leaving the finite algebra fixed. -/
def bc (l : D →ₐ[A] B) : D ⊗[A] R →+* B ⊗[A] R :=
  (Algebra.TensorProduct.map l (AlgHom.id A R)).toRingHom

theorem bc_tmul (l : D →ₐ[A] B) (x : D) (y : R) :
    bc R l (x ⊗ₜ[A] y) = l x ⊗ₜ[A] y := rfl

private def coord (u : R →ₗ[A] A) : D ⊗[A] R →ₗ[A] D :=
  (TensorProduct.rid A D).toLinearMap.comp (TensorProduct.map LinearMap.id u)

private theorem coord_tmul (u : R →ₗ[A] A) (x : D) (y : R) :
    coord R u (x ⊗ₜ[A] y) = u y • x := by
  simp [coord]

private theorem coord_bc (u : R →ₗ[A] A) (l : D →ₐ[A] B) (x : D ⊗[A] R) :
    coord R u (bc R l x) = l (coord R u x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul d y => rw [bc_tmul, coord_tmul, coord_tmul, map_smul]

private theorem dual [Module.Finite A R] [Module.Projective A R] :
    ∃ (n : ℕ) (f : Fin n → R →ₗ[A] A) (e : Fin n → R), ∀ x, ∑ i, f i x • e i = x := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin' A R
  obtain ⟨s, hs⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hv)
  refine ⟨n, fun i => (LinearMap.proj i).comp s, fun i => v (Pi.single i 1), fun x => ?_⟩
  have he (y : Fin n → A) : ∑ i, y i • Pi.single i 1 = y := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  change ∑ i, s x i • v (Pi.single i 1) = x
  simp only [← map_smul, ← map_sum, he, ← LinearMap.comp_apply, hs, LinearMap.id_apply]

private theorem expand {n : ℕ} {f : Fin n → R →ₗ[A] A} {e : Fin n → R}
    (he : ∀ x, ∑ i, f i x • e i = x) (z : D ⊗[A] R) :
    ∑ i, coord R (f i) z ⊗ₜ[A] e i = z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]
  | tmul d y => simp only [coord_tmul, smul_tmul, ← tmul_sum, he]

variable {l : D →ₐ[A] B} {r : D →ₐ[A] C} {p : B →ₐ[A] E} {q : C →ₐ[A] E}

theorem tensor_cut [Module.Finite A R] [Module.Projective A R]
    (H : Cut l.toRingHom r.toRingHom p.toRingHom q.toRingHom) :
    Cut (bc R l) (bc R r) (bc R p) (bc R q) := by
  obtain ⟨n, f, e, he⟩ := dual (A := A) R
  constructor
  · intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul d y =>
      simp only [bc_tmul]
      exact congrArg (fun a : E => a ⊗ₜ[A] y) (H.comm d)
  · intro x y hl hr
    have h (i) : coord R (f i) x = coord R (f i) y := by
      apply H.sep
      · simpa only [coord_bc] using! congrArg (coord R (f i)) hl
      · simpa only [coord_bc] using! congrArg (coord R (f i)) hr
    exact (expand R he x).symm.trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (fun a : D => a ⊗ₜ[A] e i) (h i)).trans (expand R he y))
  · intro x y h
    have hi (i) := H.glue (coord R (f i) x) (coord R (f i) y) (by
      simpa only [coord_bc] using! congrArg (coord R (f i)) h)
    choose z hz hz' using hi
    change ∀ i, l (z i) = _ at hz
    change ∀ i, r (z i) = _ at hz'
    refine ⟨∑ i, z i ⊗ₜ[A] e i, ?_, ?_⟩
    · simp only [map_sum, bc_tmul, hz, expand R he]
    · simp only [map_sum, bc_tmul, hz', expand R he]
  · intro z
    choose x y h using fun i => H.diff (coord R (f i) z)
    change ∀ i, p (x i) - q (y i) = _ at h
    refine ⟨∑ i, x i ⊗ₜ[A] e i, ∑ i, y i ⊗ₜ[A] e i, ?_⟩
    simp only [map_sum, bc_tmul, ← Finset.sum_sub_distrib, ← sub_tmul, h, expand R he]

section Continuous

variable [UniformSpace D] [UniformSpace B] [IsTopologicalRing B] [Module.Finite A R]

theorem continuous_bc [TopologicalSpace (D ⊗[A] R)] [TopologicalSpace (B ⊗[A] R)]
    [IsModuleTopology D (D ⊗[A] R)] [IsModuleTopology B (B ⊗[A] R)]
    (hl : Continuous l.toRingHom) : Continuous (bc R l) := by
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] R)
  have := IsModuleTopology.toContinuousSMul B (B ⊗[A] R)
  apply IsModuleTopology.continuous_of_ringHom (R := D)
  exact (continuous_algebraMap B (B ⊗[A] R)).comp hl

end Continuous

variable [UniformSpace D] [UniformSpace B] [UniformSpace C] [UniformSpace E]
    [IsTopologicalRing D] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing E]
    [IsUniformAddGroup D] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup E]
    [CompleteSpace D] [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
    [IsTateRing D] [IsTateRing B] [IsTateRing C] [IsTateRing E]
    [T0Space D] [T0Space B] [T0Space C] [T0Space E]
    [Module.Finite A R] [Algebra.Etale A R]

theorem complete_tensor [UniformSpace (D ⊗[A] R)]
    [IsUniformAddGroup (D ⊗[A] R)] [IsModuleTopology D (D ⊗[A] R)] :
    CompleteSpace (D ⊗[A] R) ∧ T2Space (D ⊗[A] R) := by
  have : Module.FinitePresentation D (D ⊗[A] R) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective D (D ⊗[A] R) := Module.Flat.projective_of_finitePresentation
  exact (isNaturallyComplete_iff (A := D) (M := D ⊗[A] R)).mp IsNaturallyComplete.of_projective

set_option maxHeartbeats 2200000 in
/-- Finite étale base change of a strictly exact binary cut, with the usual finite
module topologies on the tensor products. No uniformity of the extension is used. -/
theorem strict_tensor (H : StrictCut l.toRingHom r.toRingHom p.toRingHom q.toRingHom) :
    letI := moduleTopology D (D ⊗[A] R)
    letI := moduleTopology B (B ⊗[A] R)
    letI := moduleTopology C (C ⊗[A] R)
    letI := moduleTopology E (E ⊗[A] R)
    StrictCut (bc R l) (bc R r) (bc R p) (bc R q) := by
  let := moduleTopology D (D ⊗[A] R)
  let := moduleTopology B (B ⊗[A] R)
  let := moduleTopology C (C ⊗[A] R)
  let := moduleTopology E (E ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (D ⊗[A] R) := IsTateRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := D) R
  have : IsModuleTopology B (B ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] R)
  have : IsUniformAddGroup (B ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (B ⊗[A] R) := IsTateRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := B) R
  have : IsModuleTopology C (C ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing C (C ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (C ⊗[A] R)
  have : IsUniformAddGroup (C ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (C ⊗[A] R) := IsTateRing.of_isModuleTopology (A := C)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := C) R
  have : IsModuleTopology E (E ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing E (E ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (E ⊗[A] R)
  have : IsUniformAddGroup (E ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (E ⊗[A] R) := IsTateRing.of_isModuleTopology (A := E)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := E) R
  have : Module.FinitePresentation A R := Module.FinitePresentation.of_finite_of_finitePresentation A R
  have : Module.Projective A R := Module.Flat.projective_of_finitePresentation
  exact strict_of_complete (tensor_cut R H.toCut) (continuous_bc R H.cl) (continuous_bc R H.cr)
    (continuous_bc R H.cp) (continuous_bc R H.cq)

end ScottishNine.Laurent
end
