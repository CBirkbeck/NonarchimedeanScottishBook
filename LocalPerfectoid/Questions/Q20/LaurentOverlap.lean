module
public import LocalPerfectoid.Questions.Q20.LaurentRatio

/-! # The universal property and the standard Laurent overlap -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace
attribute [local instance] Classical.decEq

variable {A : Type} [CommRing A] [TopologicalSpace A]

/-- The intersection of the two Laurent domains of `f`, specified by its
universal property for maps to complete Hausdorff Tate rings. -/
def Overlap {E : Type} [CommRing E] [TopologicalSpace E] (f : A) (j : A →+* E) : Prop :=
  Continuous j ∧ IsPowerBounded (j f) ∧ Outside (j f) ∧
  ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] (ρ : A →+* R),
    Continuous ρ → IsPowerBounded (ρ f) → Outside (ρ f) →
      ∃! k : E →+* R, Continuous k ∧ k.comp j = ρ

variable {E T : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]
    [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsTateRing T] [CompleteSpace T] [T2Space T]
    {f : A} {j : A →+* E}

theorem Overlap.change (h : Overlap f j) {y : A}
    (he : ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
      (ρ : A →+* R), Continuous ρ →
      (IsPowerBounded (ρ f) ↔ IsPowerBounded (ρ y)) ∧ (Outside (ρ f) ↔ Outside (ρ y))) :
    Overlap y j := by
  obtain ⟨hj, hb, ho, h⟩ := h
  refine ⟨hj, (he E j hj).1.mp hb, (he E j hj).2.mp ho, ?_⟩
  intro R _ _ _ _ _ _ _ ρ hρ h₁ h₂
  exact h R ρ hρ ((he R ρ hρ).1.mpr h₁) ((he R ρ hρ).2.mpr h₂)

theorem Overlap.transfer (h : Overlap f j) {i : A →+* T} (h' : Overlap f i) :
    ∃ k : T →+* E, Continuous k ∧ Function.Surjective k ∧ k.comp i = j ∧
      ∀ x, IsPowerBounded (k x) → IsPowerBounded x := by
  obtain ⟨hj, hb, ho, h⟩ := h
  obtain ⟨hi, hb', ho', h'⟩ := h'
  obtain ⟨k, ⟨hk, he⟩, _⟩ := h' E j hj hb ho
  obtain ⟨l, ⟨hl, he'⟩, _⟩ := h T i hi hb' ho'
  have e₁ : k.comp l = RingHom.id E :=
    (h E j hj hb ho).unique
      ⟨hk.comp hl, by rw [RingHom.comp_assoc, he', he]⟩ ⟨continuous_id, RingHom.id_comp _⟩
  have e₂ : l.comp k = RingHom.id T :=
    (h' T i hi hb' ho').unique
      ⟨hl.comp hk, by rw [RingHom.comp_assoc, he, he']⟩ ⟨continuous_id, RingHom.id_comp _⟩
  refine ⟨k, hk, fun x ↦ ⟨l x, DFunLike.congr_fun e₁ x⟩, he, fun x hx ↦ ?_⟩
  have ex : l (k x) = x := DFunLike.congr_fun e₂ x
  exact ex ▸ hx.map_of_isTateRing hl.continuousAt

theorem canonical_overlap [IsTopologicalRing A] (f : A) (P : PairOfDefinition A)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away (1 * f) S]
    (hden : P.HasDenominatorPower ({f * f, f, 1} : Finset A) (1 * f) S) :
    letI := P.locUniformSpace ({f * f, f, 1} : Finset A) (1 * f) S hden
    letI := P.isUniformAddGroup_locUniformSpace ({f * f, f, 1} : Finset A) (1 * f) S hden
    letI := P.isTopologicalRing_locUniformSpace ({f * f, f, 1} : Finset A) (1 * f) S hden
    Overlap f (P.toCompletionLoc ({f * f, f, 1} : Finset A) (1 * f) S hden) := by
  let T : Finset A := {f * f, f, 1}
  let _ := P.locUniformSpace T (1 * f) S hden
  have _ := P.isUniformAddGroup_locUniformSpace T (1 * f) S hden
  have _ := P.isTopologicalRing_locUniformSpace T (1 * f) S hden
  have _ := P.isHuberRing_locUniformSpace T (1 * f) S hden
  refine ⟨P.continuous_toCompletionLoc T _ S hden, ?_, ?_, ?_⟩
  · have h := isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace T _ S hden (t := f * f) (by simp [T]))
    have he : (divBy (f * f) (1 * f) : S) = algebraMap A S f := by
      rw [show f * f = f * (1 * f) by rw [one_mul], divBy_mul_cancel_right]
    rw [he] at h
    simpa only [toCompletionLoc_apply] using h
  · refine ⟨((divBy 1 (1 * f) : S) : Completion S), ?_,
      isPowerBounded_completion_coe_of_isPowerBounded
        (P.isPowerBounded_divBy_locUniformSpace T _ S hden (t := 1) (by simp [T]))⟩
    have he : algebraMap A S f * divBy 1 (1 * f) = 1 := calc
      _ = algebraMap A S (1 * f) * divBy 1 (1 * f) := by
        rw [map_mul, map_one, one_mul (algebraMap A S f)]
      _ = _ := by rw [algebraMap_mul_divBy, map_one]
    rw [toCompletionLoc_apply, ← Completion.coe_mul, he, Completion.coe_one]
  intro R _ _ _ _ _ _ _ ρ hρ hb ho
  obtain ⟨y, hy, hy'⟩ := ho
  have h₁ : ρ (1 * f) * y = 1 := by rw [one_mul, hy]
  have hs := IsUnit.of_mul_eq_one _ h₁
  apply P.existsUnique_continuous_ringHom_completion_locTopology T _ S hden hρ.continuousAt hs
  intro t ht
  have h₂ : (↑hs.unit⁻¹ : R) = y := hs.mul_left_cancel (hs.mul_val_inv.trans h₁.symm)
  rw [h₂]
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · rwa [map_mul, mul_assoc, hy, mul_one]
  · rw [hy]; exact isPowerBounded_one
  · rwa [map_one, one_mul]

end ScottishTwenty.Shell
end
