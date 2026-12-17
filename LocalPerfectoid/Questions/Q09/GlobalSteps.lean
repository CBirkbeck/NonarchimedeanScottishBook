module

public import LocalPerfectoid.Questions.Q09.TensorSteps
public import LocalPerfectoid.Questions.Q09.Realize
public import LocalPerfectoid.Questions.Q09.LaurentTree
public import LocalPerfectoid.Questions.Q09.LaurentCover
public import TauCeti.RingTheory.Huber.ModuleTopology.Uniform

/-! # Global graph strictness for a finite étale algebra

We descend a property on subsets of the base. It quantifies over every
complete stably uniform Tate realization whose adic image is in that
subset. Thus each binary cut may be taken in the current ring, with no
comparison of different presentations needed.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology Laurent LaurentTree TensorProduct

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Module.Finite A R] [Algebra.Etale A R]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] {P : PairOfDefinition A}

def Over (g : R) (fs : List R) (U : P.Presentation) : Prop :=
  ∀ (D : Type) [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D] [IsStablyUniform D]
    (σ : A →+* D) (hc : Continuous σ),
    (∀ x, pull hc x ∈ domain (powerBoundedSubring A) U) → BaseSteps σ g fs

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem over_cuts (g : R) (fs : List R) :
    Cuts (P := P) (powerBoundedSubring A) (Over g fs) := by
  intro U c a b _ hdiv hbound left right both D _ _ _ _ _ _ _ _ σ hc hx
  obtain ⟨hs, _⟩ := realize (σ := σ) (T := U.num) (s := U.den) hx
  have hb := isUnit_of_dvd_unit (map_dvd σ hdiv) hs
  let f := σ a * (↑hb.unit⁻¹ : D)
  have he : σ a = σ b * f := by
    unfold f
    rw [mul_left_comm, hb.mul_val_inv, mul_one]
  obtain ⟨B, C, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    l, r, p, q, H, hl, ⟨y, hy, hy'⟩, hp, ⟨z, hz, hz'⟩⟩ := exists_laurent f
  obtain ⟨el, er, eo⟩ := domains (powerBoundedSubring A) hbound a
  have low {Z : Type} [CommRing Z] [TopologicalSpace Z] [IsTopologicalRing Z] [IsTateRing Z]
      {τ : D →+* Z} (ht : Continuous τ) (h : IsPowerBounded (τ f)) (x) :
      let v := pull (σ := τ.comp σ) (ht.comp hc) x
      v.val.valuation a ≤ v.val.valuation b :=
    pull_le (σ := τ.comp σ) (ht.comp hc)
      ⟨τ f, h, by simp only [RingHom.comp_apply, he, map_mul]⟩ x
  have high {Z : Type} [CommRing Z] [TopologicalSpace Z] [IsTopologicalRing Z] [IsTateRing Z]
      {τ : D →+* Z} (ht : Continuous τ) {w : Z} (hu : τ f * w = 1)
      (h : IsPowerBounded w) (x) :
      let v := pull (σ := τ.comp σ) (ht.comp hc) x
      v.val.valuation b ≤ v.val.valuation a :=
    pull_le (σ := τ.comp σ) (ht.comp hc)
      ⟨w, h, by simp only [RingHom.comp_apply, he, map_mul, mul_assoc, hu, mul_one]⟩ x
  apply BaseSteps.descend σ g fs H
  · apply left B (l.comp σ) (H.cl.comp hc)
    intro x
    rw [el]
    exact ⟨comap_mem_comp H.cl hx x, low H.cl hl x⟩
  · apply right C (r.comp σ) (H.cr.comp hc)
    intro x
    rw [er]
    exact ⟨comap_mem_comp H.cr hx x, high H.cr hy hy' x⟩
  apply both E (p.comp (l.comp σ)) (H.cp.comp (H.cl.comp hc))
  intro x
  rw [eo]
  have hpl : Continuous (p.comp l) := H.cp.comp H.cl
  exact ⟨comap_mem_comp hpl hx x, le_antisymm (low hpl hp x) (high hpl hz hz' x)⟩

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] [IsModuleTopology A R]

/-- Each point of the base admits a neighbourhood on which the graph
is regular after every stably uniform base restriction. -/
theorem local_over (P : PairOfDefinition A) {q : A} (hq : IsUnit q)
    (g : R) (fs : List R) (x : spa (powerBoundedSubring A)) :
    ∃ U : P.Presentation, x ∈ domain (powerBoundedSubring A) U ∧
      ∀ V : P.Presentation, domain (powerBoundedSubring A) V ⊆ domain (powerBoundedSubring A) U →
        Over g (algebraMap A R q :: fs) V := by
  have : ContinuousSMul A R := IsModuleTopology.toContinuousSMul A R
  obtain ⟨U, hx, _, hU⟩ := etale_neighbourhood (continuous_algebraMap A R) P x hq g fs
  refine ⟨U, hx, ?_⟩
  intro V hv D _ _ _ _ _ _ _ _ σ hc him
  let := σ.toAlgebra
  let := moduleTopology D (D ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (D ⊗[A] R) := IsTateRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := D) R
  have : IsUniform D := IsStablyUniform.isUniform
  have : IsUniform (D ⊗[A] R) := IsUniform.of_isModuleTopology_of_etale (A := D)
  have : ContinuousSMul D (D ⊗[A] R) := IsModuleTopology.toContinuousSMul D _
  let φ := rightIn A R D
  have hcomm : φ.comp (algebraMap A R) = (algebraMap D (D ⊗[A] R)).comp σ := by
    apply RingHom.ext
    intro a
    let e : R →ₐ[A] D ⊗[A] R := Algebra.TensorProduct.includeRight
    exact (e.commutes a).trans (IsScalarTower.algebraMap_apply A D _ a)
  have hφ : Continuous φ := by
    apply IsModuleTopology.continuous_of_ringHom (R := A)
    rw [hcomm]
    exact (continuous_algebraMap D _).comp hc
  have hm (y : spa (powerBoundedSubring (D ⊗[A] R))) :
      comap (φ.comp (algebraMap A R)) y.val ∈
        rationalSubset (powerBoundedSubring A) U.num U.den := by
    rw [hcomm]
    exact comap_mem_comp (σ := σ) (continuous_algebraMap D _) (fun z ↦ hv (him z)) y
  obtain ⟨hd, hr⟩ := realize hm
  exact hU _ φ hφ hd hr

/-- Global strictness and uniformity of the successive unmodified equations
after adjoining the base unit q. -/
theorem global_steps [Nontrivial A] [IsStablyUniform A] {q : A} (hq : IsUnit q)
    (g : R) (fs : List R) : BaseSteps (RingHom.id A) g (algebraMap A R q :: fs) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let Ap := powerBoundedSubring A
  have : Nonempty (spa Ap) := by
    by_contra hn
    have hm (y : spa Ap) : comap (RingHom.id A) y.val ∈ rationalSubset Ap ∅ 0 :=
      (hn ⟨y⟩).elim
    obtain ⟨hz, _⟩ := realize hm
    exact hz.ne_zero rfl
  choose U hu h using local_over P hq g fs
  let V := fun i ↦ domain Ap (U i)
  have ho (i) : IsOpen (V i) := isOpen_val_preimage_rationalSubset _ _ _
  have hc : ⋃ i, V i = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hu x⟩
  have h' := LaurentTree.global (P := P) Ap V ho hc (Over g (algebraMap A R q :: fs))
    (over_cuts _ _) (fun W _ i ↦ h i W)
  apply h' A (RingHom.id A) continuous_id
  intro x
  rw [domain_trivial]
  exact Set.mem_univ _

end ScottishNine.Branch
end
