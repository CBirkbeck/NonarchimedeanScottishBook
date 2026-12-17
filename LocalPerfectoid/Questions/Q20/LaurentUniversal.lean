module
public import LocalPerfectoid.Questions.Q20.LaurentOverlap

/-! # The two halves of a Laurent cover and comparison by universal properties -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace
open ScottishThirty.Patching ScottishNine.Laurent
attribute [local instance] Classical.decEq

section
variable {A B : Type} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

/-- Universal Tate algebra on which the image of `f` is power-bounded. -/
def Inside (f : A) (j : A →+* B) : Prop :=
  Continuous j ∧ IsPowerBounded (j f) ∧
  ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] (ρ : A →+* R),
    Continuous ρ → IsPowerBounded (ρ f) →
      ∃! k : B →+* R, Continuous k ∧ k.comp j = ρ

/-- Universal Tate algebra on which the image of `f` is a unit with power-bounded inverse. -/
def Exterior (f : A) (j : A →+* B) : Prop :=
  Continuous j ∧ Outside (j f) ∧
  ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] (ρ : A →+* R),
    Continuous ρ → Outside (ρ f) →
      ∃! k : B →+* R, Continuous k ∧ k.comp j = ρ

theorem canonical_inside [IsTopologicalRing A] (f : A) (P : PairOfDefinition A)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away (1 : A) S]
    (hden : P.HasDenominatorPower ({f, 1} : Finset A) 1 S) :
    letI := P.locUniformSpace ({f, 1} : Finset A) 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace ({f, 1} : Finset A) 1 S hden
    letI := P.isTopologicalRing_locUniformSpace ({f, 1} : Finset A) 1 S hden
    Inside f (P.toCompletionLoc ({f, 1} : Finset A) 1 S hden) := by
  let T : Finset A := {f, 1}
  let _ := P.locUniformSpace T 1 S hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hden
  have _ := P.isHuberRing_locUniformSpace T 1 S hden
  refine ⟨P.continuous_toCompletionLoc T _ S hden, ?_, ?_⟩
  · have h := isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace T _ S hden (t := f) (by simp [T]))
    rw [show (divBy f 1 : S) = algebraMap A S f by
      simpa using divBy_mul_cancel_right (S := S) f 1] at h
    simpa only [toCompletionLoc_apply] using h
  intro R _ _ _ _ _ _ _ ρ hρ hb
  have hs : IsUnit (ρ 1) := (map_one ρ).symm ▸ isUnit_one
  apply P.existsUnique_continuous_ringHom_completion_locTopology T _ S hden hρ.continuousAt hs
  intro t ht
  have he : (↑hs.unit⁻¹ : R) = 1 := hs.mul_left_cancel
    (hs.mul_val_inv.trans (by rw [mul_one, map_one]))
  rw [he, mul_one]
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact hb
  · rw [map_one]; exact isPowerBounded_one

theorem canonical_exterior [IsTopologicalRing A] (f : A) (P : PairOfDefinition A)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away f S]
    (hden : P.HasDenominatorPower ({1} : Finset A) f S) :
    letI := P.locUniformSpace ({1} : Finset A) f S hden
    letI := P.isUniformAddGroup_locUniformSpace ({1} : Finset A) f S hden
    letI := P.isTopologicalRing_locUniformSpace ({1} : Finset A) f S hden
    Exterior f (P.toCompletionLoc ({1} : Finset A) f S hden) := by
  let T : Finset A := {1}
  let _ := P.locUniformSpace T f S hden
  have _ := P.isUniformAddGroup_locUniformSpace T f S hden
  have _ := P.isTopologicalRing_locUniformSpace T f S hden
  have _ := P.isHuberRing_locUniformSpace T f S hden
  refine ⟨P.continuous_toCompletionLoc T _ S hden, ?_, ?_⟩
  · exact ⟨((divBy 1 f : S) : Completion S), by simp [← Completion.coe_mul, Completion.coe_one],
      isPowerBounded_completion_coe_of_isPowerBounded
        (P.isPowerBounded_divBy_locUniformSpace T _ S hden (t := 1) (by simp [T]))⟩
  intro R _ _ _ _ _ _ _ ρ hρ ho
  obtain ⟨y, hy, hb⟩ := ho
  have hs := IsUnit.of_mul_eq_one _ hy
  apply P.existsUnique_continuous_ringHom_completion_locTopology T _ S hden hρ.continuousAt hs
  intro t ht
  have he : (↑hs.unit⁻¹ : R) = y := hs.mul_left_cancel (hs.mul_val_inv.trans hy.symm)
  rw [he, Finset.mem_singleton.mp ht, map_one, one_mul]
  exact hb

end

section
variable {A : Type} [CommRing A]
  {B B' : Type} [CommRing B] [CommRing B'] [TopologicalSpace B] [TopologicalSpace B']

private theorem comparison {l : A →+* B} {l' : A →+* B'}
    (h₁ : ∃! k : B →+* B', Continuous k ∧ k.comp l = l')
    (h₂ : ∃! k : B' →+* B, Continuous k ∧ k.comp l' = l)
    (h₃ : ∃! k : B →+* B, Continuous k ∧ k.comp l = l)
    (h₄ : ∃! k : B' →+* B', Continuous k ∧ k.comp l' = l') :
    ∃ k : B →+* B', Continuous k ∧ Function.Bijective k ∧ k.comp l = l' := by
  obtain ⟨i, ⟨hi, ei⟩, _⟩ := h₁
  obtain ⟨j, ⟨hj, ej⟩, _⟩ := h₂
  have e₁ : j.comp i = RingHom.id B :=
    h₃.unique ⟨hj.comp hi, by rw [RingHom.comp_assoc, ei, ej]⟩ ⟨continuous_id, RingHom.id_comp _⟩
  have e₂ : i.comp j = RingHom.id B' :=
    h₄.unique ⟨hi.comp hj, by rw [RingHom.comp_assoc, ej, ei]⟩ ⟨continuous_id, RingHom.id_comp _⟩
  have h : Function.LeftInverse j i := fun x ↦ DFunLike.congr_fun e₁ x
  exact ⟨i, hi, ⟨h.injective, fun x ↦ ⟨j x, DFunLike.congr_fun e₂ x⟩⟩, ei⟩

end

section
variable {A : Type} [CommRing A] [TopologicalSpace A]
    {B C E : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]
    {B' C' E' : Type} [CommRing B'] [UniformSpace B'] [IsUniformAddGroup B']
    [IsTopologicalRing B'] [IsTateRing B'] [CompleteSpace B'] [T2Space B']
    [CommRing C'] [UniformSpace C'] [IsUniformAddGroup C']
    [IsTopologicalRing C'] [IsTateRing C'] [CompleteSpace C'] [T2Space C']
    [CommRing E'] [UniformSpace E'] [IsUniformAddGroup E']
    [IsTopologicalRing E'] [IsTateRing E'] [CompleteSpace E'] [T2Space E']
    {l : A →+* B} {r : A →+* C} {s : B →+* E} {t : C →+* E}
    {l' : A →+* B'} {r' : A →+* C'} {s' : B' →+* E'} {t' : C' →+* E'}

theorem cut_transfer (f : A) (H : Cut l r s t)
    (h₁ : Inside f l) (h₂ : Exterior f r) (h₃ : Overlap f (s.comp l))
    (hs : Continuous s) (ht : Continuous t)
    (h₁' : Inside f l') (h₂' : Exterior f r') (h₃' : Overlap f (s'.comp l'))
    (hs' : Continuous s') (ht' : Continuous t') (he : ∀ x, s' (l' x) = t' (r' x)) :
    Cut l' r' s' t' := by
  obtain ⟨i, hi, hi', ei⟩ := comparison (h₁.2.2 B' l' h₁'.1 h₁'.2.1) (h₁'.2.2 B l h₁.1 h₁.2.1)
    (h₁.2.2 B l h₁.1 h₁.2.1) (h₁'.2.2 B' l' h₁'.1 h₁'.2.1)
  obtain ⟨j, hj, hj', ej⟩ := comparison (h₂.2.2 C' r' h₂'.1 h₂'.2.1) (h₂'.2.2 C r h₂.1 h₂.2.1)
    (h₂.2.2 C r h₂.1 h₂.2.1) (h₂'.2.2 C' r' h₂'.1 h₂'.2.1)
  obtain ⟨k, hk, hk', ek⟩ := comparison
    (h₃.2.2.2 E' _ h₃'.1 h₃'.2.1 h₃'.2.2.1) (h₃'.2.2.2 E _ h₃.1 h₃.2.1 h₃.2.2.1)
    (h₃.2.2.2 E _ h₃.1 h₃.2.1 h₃.2.2.1) (h₃'.2.2.2 E' _ h₃'.1 h₃'.2.1 h₃'.2.2.1)
  have e₁ : s'.comp i = k.comp s :=
    (h₁.2.2 E' _ h₃'.1 h₃'.2.1).unique
      ⟨hs'.comp hi, by rw [RingHom.comp_assoc, ei]⟩ ⟨hk.comp hs, by rw [RingHom.comp_assoc, ek]⟩
  have e₂ : t'.comp j = k.comp t :=
    (h₂.2.2 E' _ h₃'.1 h₃'.2.2.1).unique
      ⟨ht'.comp hj, by rw [RingHom.comp_assoc, ej]; exact RingHom.ext (fun x ↦ (he x).symm)⟩
      ⟨hk.comp ht, by rw [RingHom.comp_assoc, show t.comp r = s.comp l from
        RingHom.ext (fun x ↦ (H.comm x).symm), ek]⟩
  have E₁ (x) : s' (i x) = k (s x) := DFunLike.congr_fun e₁ x
  have E₂ (x) : t' (j x) = k (t x) := DFunLike.congr_fun e₂ x
  rw [← ei, ← ej] at he ⊢
  refine ⟨he, fun x y hx hy ↦ H.sep x y (hi'.1 hx) (hj'.1 hy), ?_, ?_⟩
  · intro x y h
    obtain ⟨u, rfl⟩ := hi'.2 x
    obtain ⟨v, rfl⟩ := hj'.2 y
    rw [E₁, E₂] at h
    obtain ⟨a, ha, hb⟩ := H.glue u v (hk'.1 h)
    exact ⟨a, congrArg i ha, congrArg j hb⟩
  intro z
  obtain ⟨u, rfl⟩ := hk'.2 z
  obtain ⟨x, y, h⟩ := H.diff u
  exact ⟨i x, j y, by rw [E₁, E₂, ← map_sub, h]⟩

end
end ScottishTwenty.Shell
end
