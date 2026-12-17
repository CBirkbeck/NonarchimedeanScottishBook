module

public import LocalPerfectoid.Questions.Q25.ClosurePresentation

/-! # Reduction after scalar extension -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct Scalar

variable {K C A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C] [CompleteSpace C]
    [CommRing A] [Algebra K A] [NormedCommRing B] [NormedAlgebra C B]
    [IsUltrametricDist B] [CompleteSpace B] [Algebra K B] [IsScalarTower K C B]
    (f : A →ₐ[K] A) (g : B →ₐ[C] B) (q : A →ₐ[K] B)
    (hc : ∀ x : A →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
      ∃ y : B →ₐ[C] C, ∀ a, y (q a) = x a)
    (he : ∀ a, q (f a) = g (q a))

local notation "R" => B ⧸ nilradical B
local notation "π" => Ideal.Quotient.mkₐ C (nilradical B)

omit [IsUltrametricDist B] [CompleteSpace B] [IsScalarTower K C B] [NormedAlgebra K C]
    [CompleteSpace C] [CompleteSpace K] [IsUltrametricDist C] [IsUltrametricDist K] in
private theorem nontrivial_of_le {D : Type} [CommRing D] [Algebra K D] [Nontrivial D]
    (r : D →ₐ[K] B) (hl : ∀ d, supSeminorm K d ≤ supSeminorm C (r d)) :
    Nontrivial B := by
  have h := hl (algebraMap K D 1)
  rw [supSeminorm_algebraMap, norm_one] at h
  refine ⟨r (algebraMap K D 1), 0, fun heq ↦ ?_⟩
  rw [heq, supSeminorm_zero] at h
  exact one_pos.not_ge h

omit [IsUltrametricDist B] [CompleteSpace B] in
include hc in
theorem target_nontrivial [Nontrivial A] [IsAlgClosed C] (hA : IsAffinoidAlgebra K A)
    (hB : IsAffinoidAlgebra C B) : Nontrivial B := by
  let L : IntermediateField K C := ⊥
  have : FiniteDimensional K L := by unfold L; infer_instance
  have := (Scalar.injective (K := K) (A := A) L).nontrivial
  exact nontrivial_of_le (K := K) (C := C) (D := L ⊗[K] A) (stage q L) (stage_le hA hB q L hc)

omit [IsUltrametricDist B] [CompleteSpace B] [CompleteSpace K] [IsUltrametricDist C]
    [CompleteSpace C] [IsUltrametricDist K] [IsScalarTower K C B] in
include hc in
theorem red_char (x : A →ₐ[K] C) (hx : ∀ a, ‖x a‖ ≤ supSeminorm K a) :
    ∃ y : R →ₐ[C] C, ∀ a, y (π (q a)) = x a := by
  obtain ⟨y, hy⟩ := hc x hx
  have h : ∀ b ∈ nilradical B, y b = 0 := fun b hb ↦
    isNilpotent_iff_eq_zero.mp ((mem_nilradical.mp hb).map y)
  exact ⟨Ideal.Quotient.liftₐ _ y h, hy⟩

omit [IsUltrametricDist B] [CompleteSpace B] [CompleteSpace K] [IsUltrametricDist K]
    [IsUltrametricDist C] [CompleteSpace C] [NormedAlgebra K C] [IsScalarTower K C B] in
include he in
theorem red_dynamics :
    ∃ u : R →ₐ[C] R, ∀ a, π (q (f a)) = u (π (q a)) := by
  have h : ∀ b ∈ nilradical B, ((π).comp g) b = 0 := fun b hb ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ((mem_nilradical.mp hb).map g))
  refine ⟨Ideal.Quotient.liftₐ _ ((π).comp g) h, fun a ↦ ?_⟩
  rw [he]
  rfl

omit [IsUltrametricDist B] [CompleteSpace B] [CompleteSpace K] [IsUltrametricDist K]
    [IsUltrametricDist C] [CompleteSpace C] in
theorem red_dense (hd : Dense (finitePart (C := C) q : Set B)) :
    Dense (finitePart (C := C) (((π).restrictScalars K).comp q) : Set R) := by
  have h : Set.range (fun x : finitePart (C := C) q ↦ π (x : B)) ⊆
      (finitePart (C := C) (((π).restrictScalars K).comp q) : Set R) := by
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    obtain ⟨L, hL, u, rfl⟩ := (mem_finitePart (C := C) q b).mp hb
    refine (mem_finitePart (C := C) _ _).mpr ⟨L, hL, u, ?_⟩
    change stage _ L u = π (stage q L u)
    clear hb
    induction u using TensorProduct.inductionOn with
    | tmul l a =>
      rw [stage_tmul, stage_tmul, map_mul, AlgHom.commutes]
      rfl
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hπ : DenseRange π := (Ideal.Quotient.mkₐ_surjective _ _).denseRange
  exact (hπ.comp hd.denseRange_subtypeVal continuous_quot_mk).mono h

section Test

variable {A' : Type} [NormedCommRing A'] [NormedAlgebra K A'] [IsUltrametricDist A']
    [CompleteSpace A'] [Nontrivial A'] [IsAlgClosed C]
    (hA' : IsAffinoidAlgebra K A') (hB : IsAffinoidAlgebra C B)
    (F : A' →ₐ[K] A') (hF : F.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

include hF hB in
theorem reduced_comparison (j : A' →ₐ[K] B)
    (hd : Dense (finitePart (C := C) j : Set B))
    (hc' : ∀ x : A' →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
      ∃ y : B →ₐ[C] C, ∀ a, y (j a) = x a)
    (he' : ∀ a, j (F a) = g (j a)) (hj : Continuous j) :
    Nontrivial R ∧ ∃ u : R →ₐ[C] R,
      (AffinoidLimit F.toRingHom p ↔ ∃ δ : ℝ, δ < 1 ∧ Approx (K := C) (A := R) u p (· ≤ δ)) ∧
      (Condition hA' F p ↔ Approx (K := C) (A := R) u p (· < 1)) := by
  let := hB.isClosed_ideal (nilradical B)
  let i := ((π).restrictScalars K).comp j
  have hci := red_char j hc'
  have hdi := red_dense j hd
  have hi : Continuous i := continuous_quot_mk.comp hj
  obtain ⟨u, hu⟩ := red_dynamics F g j he'
  exact ⟨target_nontrivial i hci hA' (hB.quotient _), u,
    geometric_iff hA' F hF p (hB.quotient _) u i hdi hci hu hi,
    geometric_test hA' F p (hB.quotient _) u i hdi hci hu hi⟩

end Test

end ScottishTwentyFive.Eventual.Geometric
end
