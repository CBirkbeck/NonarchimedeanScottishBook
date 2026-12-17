module
public import LocalPerfectoid.Questions.Q21.StrictCut
public import LocalPerfectoid.Questions.Q21.ProjectiveCut
public import LocalPerfectoid.Questions.Q21.Branch
public import LocalPerfectoid.Questions.Q21.EtaleRoot
public import LocalPerfectoid.Questions.Q21.EtaleSteps
public import LocalPerfectoid.Questions.Q09.GraphComparison

/-! # Stable uniformity of a tame root under a strict divisor hypothesis

For the monic extension t^d = z the étale calculation applies off the
zero locus of z. At the zero locus use scalar comparisons on a common
base neighbourhood. Descent for the resulting graph steps only needs
finite projectivity. Multiplication by z must remain strict through the
Laurent cuts, including their intersections.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology TensorProduct
open ScottishNine ScottishNine.Laurent ScottishNine.LaurentTree ScottishNine.Branch

section Global

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Module.Finite A R] [Module.Projective A R]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] {P : PairOfDefinition A}

def StrictOver (z : A) (g : R) (fs : List R) (U : P.Presentation) : Prop :=
  ∀ (D : Type) [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D] [IsStablyUniform D]
    (σ : A →+* D) (hc : Continuous σ), Strict z σ →
    (∀ x, pull hc x ∈ domain (powerBoundedSubring A) U) → BaseSteps σ g fs

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem strict_over_cuts {z : A} (hs' : Splits z) (hp' : Propagates z) (g : R) (fs : List R) :
    Cuts (P := P) (powerBoundedSubring A) (StrictOver z g fs) := by
  intro U c a b _ hdiv hbound left right both D _ _ _ _ _ _ _ _ σ hc ht hx
  obtain ⟨hs, _⟩ := realize (σ := σ) (T := U.num) (s := U.den) hx
  have hb := isUnit_of_dvd_unit (map_dvd σ hdiv) hs
  let f := σ a * (↑hb.unit⁻¹ : D)
  have he : σ a = σ b * f := by
    unfold f
    rw [mul_left_comm, hb.mul_val_inv, mul_one]
  obtain ⟨B, C, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    l, r, p, q, H, htl, htr, htp, hl, ⟨y, hy, hy'⟩, hp, ⟨z, hz, hz'⟩⟩ :=
    strict_laurent hs' hp' σ hc ht f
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
  apply descend σ g fs H
  · apply left B (l.comp σ) (H.cl.comp hc) htl
    intro x
    rw [el]
    exact ⟨comap_mem_comp H.cl hx x, low H.cl hl x⟩
  · apply right C (r.comp σ) (H.cr.comp hc) htr
    intro x
    rw [er]
    exact ⟨comap_mem_comp H.cr hx x, high H.cr hy hy' x⟩
  apply both E (p.comp (l.comp σ)) (H.cp.comp (H.cl.comp hc)) htp
  intro x
  rw [eo]
  have hpl : Continuous (p.comp l) := H.cp.comp H.cl
  exact ⟨comap_mem_comp hpl hx x, le_antisymm (low hpl hp x) (high hpl hz hz' x)⟩

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] [IsModuleTopology A R]

variable {z : A} {d : ℕ} {t : R} (b : Module.Basis (Fin d) A R)
    (hb : ∀ i, b i = t ^ i.val) (ht : t ^ d = algebraMap A R z)
    (hdec : ∀ f : R, ∃ a b, f = algebraMap A R a + t * b)
    (hd : IsUnit (d : A)) (hd' : d ≠ 0)

include hb ht hdec hd hd' in
omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem strict_local (P : PairOfDefinition A) {q : A} (hq : IsUnit q)
    (g : R) (fs : List R) (x : spa (powerBoundedSubring A)) :
    ∃ U : Set (spa (powerBoundedSubring A)), IsOpen U ∧ x ∈ U ∧
      ∀ V : P.Presentation, domain (powerBoundedSubring A) V ⊆ U →
        StrictOver z g (algebraMap A R q :: fs) V := by
  have : ContinuousSMul A R := IsModuleTopology.toContinuousSMul A R
  have hA := continuous_algebraMap A R
  have h : ∃ U : Set (spa (powerBoundedSubring A)), IsOpen U ∧ x ∈ U ∧
    (U = disc z z ∨
      ∀ (B : Type) [CommRing B] [UniformSpace B] [IsTopologicalRing B]
        [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTateRing B] [IsUniform B]
        (φ : R →+* B) (hφ : Continuous φ),
        (∀ y, pull (σ := φ.comp (algebraMap A R)) (hφ.comp hA) y ∈ U) →
        Steps g (algebraMap A R q :: fs) φ) := by
    by_cases hx : x.val.valuation z = 0
    · obtain ⟨U, ho, hu, hU⟩ := branch_steps hA hd' ht hx hdec hq g fs
      exact ⟨U, ho, hu, .inr hU⟩
    · exact ⟨_, disc_open z z, disc_mem hx le_rfl, .inl rfl⟩
  obtain ⟨U, ho, hu, hU⟩ := h
  refine ⟨U, ho, hu, ?_⟩
  intro V hv D _ _ _ _ _ _ _ _ σ hc hs him
  let := σ.toAlgebra
  let := moduleTopology D (D ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (D ⊗[A] R) := IsTateRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_projective (A := A) (D := D) R
  have : IsUniform D := IsStablyUniform.isUniform
  have : IsUniform (D ⊗[A] R) := uniform_tensor b hb ht D hd hs.1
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
  rcases hU with rfl | hU
  · have hu := (disc_realize (a := z) (c := z) σ hc (fun y ↦ hv (him y))).1
    have : Algebra.Etale D (D ⊗[A] R) := etale_tensor b hb ht D hd hu
    have he := etale_steps (hq.map σ) (φ g) (fs.map φ)
    have eq : φ (algebraMap A R q) = algebraMap D (D ⊗[A] R) (σ q) :=
      DFunLike.congr_fun hcomm q
    apply (Graph.steps_map_iff φ (RingHom.id _) g (algebraMap A R q :: fs)).mp
    rw [List.map_cons, eq]
    exact he
  · apply hU _ φ hφ
    intro y
    have he : pull (σ := φ.comp (algebraMap A R)) (hφ.comp hA) y =
        pull hc (pull (continuous_algebraMap D _) y) := by
      apply Subtype.ext
      rw [pull_val, hcomm, comap_comp, pull_val, pull_val, Function.comp_apply]
    rw [he]
    exact hv (him _)

include hb ht hdec hd hd' in
theorem strict_global [Nontrivial A] [IsStablyUniform A] (hs : Splits z) (hp : Propagates z)
    (hi : IsInducing (fun a : A ↦ z * a)) {q : A} (hq : IsUnit q)
    (g : R) (fs : List R) : BaseSteps (RingHom.id A) g (algebraMap A R q :: fs) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let Ap := powerBoundedSubring A
  have : Nonempty (spa Ap) := by
    by_contra hn
    have hm (y : spa Ap) : comap (RingHom.id A) y.val ∈ rationalSubset Ap ∅ 0 :=
      (hn ⟨y⟩).elim
    obtain ⟨hz, _⟩ := realize hm
    exact hz.ne_zero rfl
  choose V ho hu h using strict_local b hb ht hdec hd hd' P hq g fs
  have hc : ⋃ i, V i = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hu x⟩
  have h' := LaurentTree.global (P := P) Ap V ho hc (StrictOver z g (algebraMap A R q :: fs))
    (strict_over_cuts hs hp _ _) (fun W _ i ↦ h i W)
  apply h' A (RingHom.id A) continuous_id ⟨hi, Ideal.Quotient.mk_surjective.denseRange⟩
  intro x
  rw [domain_trivial]
  exact Set.mem_univ _

end Global

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [Nontrivial A] [IsStablyUniform A] {z : A}

theorem stable_basis {R : Type} [CommRing R] [Algebra A R] [Module.Finite A R]
    [Module.Projective A R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [IsModuleTopology A R] {d : ℕ} {t : R} (b : Module.Basis (Fin d) A R)
    (hb : ∀ i, b i = t ^ i.val) (ht : t ^ d = algebraMap A R z)
    (hdec : ∀ f : R, ∃ a b, f = algebraMap A R a + t * b)
    (hd : IsUnit (d : A)) (hd' : d ≠ 0) (hs : Splits z) (hp : Propagates z)
    (hz : IsInducing (fun a : A ↦ z * a)) : IsStablyUniform R := by
  have : ContinuousSMul A R := IsModuleTopology.toContinuousSMul A R
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let := moduleTopology A (A ⊗[A] R)
  have : IsModuleTopology A (A ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A (A ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (A ⊗[A] R)
  have : IsUniformAddGroup (A ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (A ⊗[A] R) := IsTateRing.of_isModuleTopology (A := A)
  obtain ⟨_, _⟩ := complete_projective (A := A) (D := A) R
  let e := Algebra.TensorProduct.lid A R
  have hi : IsUniformInducing (rightIn A R A) := by
    have hm : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    have hn : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
    have he : IsInducing e.symm := (show R ≃ₜ A ⊗[A] R from
      ⟨e.symm.toEquiv, hn, hm⟩).isInducing
    exact AddMonoidHom.isUniformInducing_of_isInducing (f := rightIn A R A) he
  have hden : DenseRange (rightIn A R A) := e.symm.surjective.denseRange
  apply Graph.stable_of_steps _ hi hden (hϖ.map (continuous_algebraMap A R))
  intro T g _ n
  rw [← map_pow]
  exact strict_global b hb ht hdec hd hd' hs hp hz (hϖ.isUnit.pow n) g T.toList

open Polynomial in
/-- Stable uniformity for the actual root extension, assuming the two
divisor properties and strictness of multiplication on the base. -/
theorem stable (p : ℕ) (hd : IsUnit ((p + 1 : ℕ) : A))
    (hz : IsInducing (fun a : A ↦ z * a)) (hs : Splits z) (hp : Propagates z) :
    IsStablyUniform (Ramified p z) := by
  refine stable_basis (AdjoinRoot.basisXPowSubC (p + 1) z)
    (AdjoinRoot.basisXPowSubC_apply (p + 1) z) (relation p z) ?_ hd
    (Nat.succ_ne_zero p) hs hp hz
  intro f
  obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective f
  refine ⟨F.coeff 0, AdjoinRoot.mk _ F.divX, ?_⟩
  let m := AdjoinRoot.mk (X ^ (p + 1) - C z)
  calc
    m F = m (X * F.divX + C (F.coeff 0)) := congrArg m F.X_mul_divX_add.symm
    _ = _ := by rw [map_add, map_mul]; exact add_comm _ _

end ScottishTwentyOne.TameRoot
end
