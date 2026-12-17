module

public import LocalPerfectoid.Questions.Q02.UniformSquare
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc

/-!
# Uniformity on completed Laurent localisations

Transfer the graph theorem to Tau Ceti's separated completed localisations.
The exactness hypothesis is on the original square. The conclusion applies
to both halves of every Laurent cover of the global ring.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph
open TauCeti.Huber
open scoped Classical

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
  [CompleteSpace A] [IsTateRing A]

omit [CompleteSpace A] [IsTateRing A] [IsUltrametricDist A] in
theorem span_pair (t s : A) (h : t = 1 ∨ s = 1) :
    Ideal.span (({t, s} : Finset A) : Set A) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  apply Ideal.subset_span
  rcases h with rfl | rfl <;> simp

omit [CompleteSpace A] [IsTateRing A] [IsUltrametricDist A] in
theorem open_pair (t s : A) (h : t = 1 ∨ s = 1) :
    IsOpen (Ideal.span (({t, s} : Finset A) : Set A) : Set A) := by
  rw [span_pair t s h]
  exact isOpen_univ

abbrev Laurent (P : PairOfDefinition A) (t s : A) (h : t = 1 ∨ s = 1) :=
  ratLoc P {t, s} s (P.hasDenominatorPower_of_isOpen_span _ _ _ (open_pair t s h))

theorem laurent_presentation (P : PairOfDefinition A) (hA : IsPowMul (norm : A → ℝ))
    (t s : A) (h : t = 1 ∨ s = 1) :
    ∃ e : Square.Mod (relation t s) ≃+* Laurent P t s h, Continuous e ∧ Continuous e.symm := by
  let T : Finset A := {t, s}
  let S := Localization.Away s
  let v := fun _ : Fin 1 ↦ t
  have ht : ∀ i, v i ∈ (T : Set A) := by simp [T, v]
  have hsp : ∀ x ∈ (T : Set A), x = s ∨ x ∈ Set.range v := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (fun h' ↦ Or.inr ⟨0, h'.symm⟩) Or.inl
  have hu : Ideal.span (insert s (T : Set A)) = ⊤ := by
    rw [Set.insert_eq_of_mem (by simp [T])]
    exact span_pair t s h
  have hd := P.hasDenominatorPower_of_isOpen_span T s S (open_pair t s h)
  let _ := P.locUniformSpace T s S hd
  have _ := P.isUniformAddGroup_locUniformSpace T s S hd
  have _ := P.isTopologicalRing_locUniformSpace T s S hd
  have hc := closed_relation (fun x ↦ hA x (by decide)) t s h
  let e := P.rationalQuotientRingEquiv T s S hd v ht hsp hu hc
  have H : ∃ e : (Restricted A ⧸ rationalRelationIdeal v s) ≃+* Laurent P t s h,
      Continuous e ∧ Continuous e.symm :=
    ⟨e, P.continuous_rationalQuotientRingEquiv T s S hd v ht hsp hu hc,
      P.continuous_rationalQuotientRingEquiv_symm T s S hd v ht hsp hu hc⟩
  dsimp only [v] at H
  rw [relation_ideal] at H
  exact H

theorem uniform_iff_laurent (P : PairOfDefinition A) (hA : IsPowMul (norm : A → ℝ))
    (t s : A) (h : t = 1 ∨ s = 1) :
    IsUniform (Square.Mod (relation t s)) ↔ IsUniform (Laurent P t s h) := by
  obtain ⟨e, he, he'⟩ := laurent_presentation P hA t s h
  exact isUniform_iff_of_ringEquiv e he he'

theorem uniform_graph_of_stable [IsStablyUniform A] (hA : IsPowMul (norm : A → ℝ))
    (t s : A) (h : t = 1 ∨ s = 1) : IsUniform (Square.Mod (relation t s)) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact (uniform_iff_laurent P hA t s h).mpr
    (IsStablyUniform.isUniform_rationalLocalization P {t, s} s (open_pair t s h))

variable {B C D : Type*} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [IsStablyUniform B] [IsStablyUniform C]

/-- In particular the conclusion holds when B and C are perfectoid and the
four specified norms are power-multiplicative. -/
theorem Square.Strict.uniform_laurent {S : Square A B C D} (H : S.Strict)
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (hC : IsPowMul (norm : C → ℝ)) (hD : IsPowMul (norm : D → ℝ))
    (P : PairOfDefinition A) (t s : A) (h : t = 1 ∨ s = 1) :
    IsUniform (Laurent P t s h) := by
  apply (uniform_iff_laurent P hA t s h).mp
  apply H.uniform_graph hA hB hC hD t s h
  · apply uniform_graph_of_stable hB
    rcases h with rfl | rfl <;> simp
  · apply uniform_graph_of_stable hC
    rcases h with rfl | rfl <;> simp

end ScottishBook.Question02.Graph
end
end
