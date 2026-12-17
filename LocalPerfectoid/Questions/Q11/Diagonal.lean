module
public import TauCeti.RingTheory.Affinoid.Subdomain.Basic
public import TauCeti.RingTheory.Affinoid.ContractiveRenorming
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Linear approximation of affinoid subdomain generators

Let A → B be an affinoid subdomain map with a presentation B = A⟨Y⟩/I.
On the fibre square both tuples of generators agree by the universal
property. Thus Yⱼ − bⱼ belongs to I B⟨Y⟩. Absorbing monomial factors
into I shows that a finite *scalar* linear combination of elements of I
approximates this difference, with any prescribed positive accuracy.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B] [IsUltrametricDist B] {m : ℕ}

abbrev Disc (A : Type) [NormedCommRing A] [IsUltrametricDist A] (m : ℕ) :=
  IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1)

abbrev coord (A : Type) [NormedCommRing A] [IsUltrametricDist A] (i : Fin m) : Disc A m :=
  ⟨X i, isRestricted_X _ i⟩

theorem linear_approx (φ : A →+* B) (hφ : Continuous φ) (I : Ideal (Disc A m))
    {y : Disc B m} (hy : y ∈ Ideal.map (restrictedMapOfContinuous hφ) I)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Disc A m) (c : J → B),
      (∀ j, f j ∈ I) ∧ ‖y - ∑ j, c j • restrictedMapOfContinuous hφ (f j)‖ < δ := by
  classical
  let ρ := restrictedMapOfContinuous (σ := Fin m) hφ
  let M := Submodule.span B (ρ '' (I : Set (Disc A m)))
  have hmul : ∀ z : Disc B m, ∀ f ∈ I, z * ρ f ∈ M.topologicalClosure := by
    intro z
    refine (denseRange_polynomialToRestricted (c := fun _ : Fin m ↦ (1 : ℝ))).induction_on z
      ?_ fun p ↦ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        M.isClosed_topologicalClosure.preimage (continuous_id.mul (continuous_const (y := ρ f)))
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro f hf
      apply M.le_topologicalClosure
      have e : polynomialToRestricted (fun _ : Fin m ↦ 1) (MvPolynomial.C a) =
          algebraMap B (Disc B m) a := by
        exact Subtype.ext (by simp)
      rw [e, ← Algebra.smul_def]
      exact M.smul_mem a (Submodule.subset_span ⟨f, hf, rfl⟩)
    | add p q hp hq =>
      intro f hf
      rw [map_add, add_mul]
      exact M.topologicalClosure.add_mem (hp f hf) (hq f hf)
    | mul_X p i hp =>
      intro f hf
      rw [map_mul, mul_assoc]
      have he : polynomialToRestricted (fun _ : Fin m ↦ 1) (MvPolynomial.X i) =
          ρ (coord A i) := by rw [polynomialToRestricted_X, show ρ (coord A i) = coord B i from
            restrictedMapOfContinuous_X hφ i]
      rw [he, ← map_mul]
      exact hp _ (I.mul_mem_left _ hf)
  have h : y ∈ M.topologicalClosure := by
    suffices ∀ z : Disc B m, z * y ∈ M.topologicalClosure by simpa using this 1
    change y ∈ Submodule.span (Disc B m) (ρ '' (I : Set (Disc A m))) at hy
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨f, hf, rfl⟩ := h; exact fun z ↦ hmul z f hf
    | zero => intro z; rw [mul_zero]; exact M.topologicalClosure.zero_mem
    | add x y _ _ hx hy =>
      intro z
      rw [mul_add]
      exact M.topologicalClosure.add_mem (hx z) (hy z)
    | smul a x _ hx =>
      intro z
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  obtain ⟨w, hw, hwy⟩ := Metric.mem_closure_iff.mp h δ hδ
  obtain ⟨s, hs, hw⟩ := Submodule.mem_span_finite_of_mem_span hw
  choose f hf he using fun j : ↥s ↦ hs j.property
  rw [← show Set.range (@Subtype.val _ (· ∈ s)) = (s : Set (Disc B m)) from Subtype.range_coe,
    Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, hc⟩ := hw
  refine ⟨↥s, inferInstance, f, c, hf, ?_⟩
  change ‖y - ∑ j, c j • ρ (f j)‖ < δ
  simp only [he, hc]
  rwa [dist_eq_norm] at hwy

variable [NormedAlgebra K A] [CompleteSpace A] [NormedAlgebra K B] [CompleteSpace B]
    {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}

def change (φ : A →ₐ[K] B) (hφ : Continuous φ) (m : ℕ) : Disc A m →ₐ[K] Disc B m :=
  { restrictedMapOfContinuous (φ := φ.toRingHom) hφ with
    commutes' := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply K A (Disc A m), RingHom.toFun_eq_coe,
        restrictedMapOfContinuous_algebraMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        φ.commutes, ← IsScalarTower.algebraMap_apply] }

theorem diagonal [IsNoetherianRing A] (h : IsAffinoidSubdomainMap φ U) (β : Disc A m →ₐ[K] B)
    (hb : Function.Surjective β) (he : ∀ a, β (algebraMap A _ a) = φ a) (i : Fin m) :
    coord B i - algebraMap B (Disc B m) (β (coord A i)) ∈
      Ideal.map (change φ (h.isAffinoidAlgebra.continuous_algHom φ) m).toRingHom
        (RingHom.ker β.toRingHom) := by
  let F := change φ (h.isAffinoidAlgebra.continuous_algHom φ) m
  let J := Ideal.map F.toRingHom (RingHom.ker β.toRingHom)
  let γ := (Ideal.Quotient.mkₐ K J).comp F
  have hh : RingHom.ker β.toRingHom ≤ RingHom.ker γ.toRingHom :=
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let l := AlgHom.liftOfSurjective β hb γ hh
  let r := (Ideal.Quotient.mkₐ K J).comp (IsScalarTower.toAlgHom K B (Disc B m))
  have hl : l.comp β = γ := AlgHom.liftOfSurjective_comp _ _ _ _
  have eq : l = r := by
    apply h.algHom_ext ((h.isAffinoidAlgebra.isRestricted_subring (τ := Fin m)).quotient J)
    apply AlgHom.ext
    intro a
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← he, ← AlgHom.comp_apply, hl, he]
    change Ideal.Quotient.mk _ (F (algebraMap A _ a)) = Ideal.Quotient.mk _ (algebraMap B _ (φ a))
    exact congrArg _ (restrictedMapOfContinuous_algebraMap _ _)
  apply Ideal.Quotient.eq.mp
  have hs := AlgHom.congr_fun hl (coord A i)
  rw [AlgHom.comp_apply, eq] at hs
  have hX : F (coord A i) = coord B i := restrictedMapOfContinuous_X _ i
  rw [← hX]
  exact hs.symm

omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace B] [IsUltrametricDist B] in
theorem scale_bounded (b : B) : ∃ t : K, t ≠ 0 ∧ IsPowerBounded (t⁻¹ • b) := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm K ‖b‖
  have h0 := (norm_nonneg _).trans_lt ht
  refine ⟨t, norm_pos_iff.mp h0, IsPowerBounded.of_norm_le_one ?_⟩
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ h0, mul_one]
  exact ht.le

/-- Bounded scalar equations for the coordinates. Each column already
has constant image modulo the presentation ideal. -/
theorem columns [IsNoetherianRing A] (hA : IsAffinoidAlgebra K A) (h : IsAffinoidSubdomainMap φ U)
    (β : Disc A m →ₐ[K] B) (hb : Function.Surjective β)
    (he : ∀ a, β (algebraMap A _ a) = φ a) (i : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Disc A m) (g : J → A) (c : J → B),
      (∀ j, β (f j) = φ (g j)) ∧ (∀ j, g j = 0 ∨ g j = 1) ∧
      (∀ j, IsPowerBounded (c j)) ∧
      ‖coord B i - ∑ j, c j • change φ (h.isAffinoidAlgebra.continuous_algHom φ) m (f j)‖ < δ := by
  let ρ := change φ (h.isAffinoidAlgebra.continuous_algHom φ) m
  obtain ⟨J, _, f, c, hf, hc⟩ := linear_approx φ.toRingHom (h.isAffinoidAlgebra.continuous_algHom φ)
    (RingHom.ker β.toRingHom) (diagonal h β hb he i) hδ
  choose t ht htc using fun j ↦ scale_bounded (K := K) (c j)
  let F : Option J → Disc A m := fun o ↦ Option.elim o 1 (fun j ↦ t j • f j)
  let G : Option J → A := fun o ↦ Option.elim o 1 (fun _ ↦ 0)
  let C : Option J → B := fun o ↦ Option.elim o (β (coord A i)) (fun j ↦ (t j)⁻¹ • c j)
  refine ⟨Option J, inferInstance, F, G, C, ?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · simp [F, G]
    · have hz : β (f j) = 0 := hf j
      simp [F, G, hz]
  · rintro (_ | j) <;> simp [G]
  · rintro (_ | j)
    · have := (hA.isRestricted_subring (τ := Fin m)).isNoetherianRing
      exact h.isAffinoidAlgebra.isPowerBounded_map β (isPowerBounded_X i)
    exact htc j
  have e (j : J) : C (some j) • ρ (F (some j)) = c j • ρ (f j) := by
    change ((t j)⁻¹ • c j) • ρ (t j • f j) = _
    rw [map_smul, smul_assoc, smul_comm (c j) (t j), inv_smul_smul₀ (ht j)]
  change ‖coord B i - ∑ j, C j • ρ (F j)‖ < δ
  rw [Fintype.sum_option]
  simp only [e]
  change ‖coord B i - (β (coord A i) • ρ 1 + _)‖ < δ
  rw [map_one, Algebra.smul_def, mul_one, ← sub_sub]
  exact hc

end ScottishEleven.Refine
end
