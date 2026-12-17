module

public import LocalPerfectoid.Questions.Q09.AnalyticLaurent
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti.Huber TauCeti.Huber.PairOfDefinition Topology Filter UniformSpace
open TauCeti.ValuationSpectrum ScottishBookQuestions LocalPerfectoid.IntegralChoice
open scoped Pointwise
attribute [local instance] Classical.decEq

/-! # Reduction to Tate rings by finitely many Laurent cuts

If 1 = c s + z with s topologically nilpotent, cut at c²s. On the
upper chart s is a unit. On the lower chart (c s)² is topologically
nilpotent, so z is a unit. This shortens a unit ideal expression by one.
The overlap is always Tate. -/

open ScottishNine.Laurent

variable {A : Type} [CommRing A] [TopologicalSpace A]
  (F : ∀ {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D], (A →+* D) → Prop)

/-- It suffices to prove an assertion on the Tate charts where one of a
prescribed finite set of generators becomes a unit, and to descend it
through strict Laurent cuts with Tate right side and overlap. -/
theorem tate_induction
    (S : Finset A) (hne : S.Nonempty) (hs : ∀ s ∈ S, IsTopologicallyNilpotent s)
    (leaf : ∀ {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
      [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D]
      (φ : A →+* D), Continuous φ → ∀ (P : PairOfDefinition D), UniformCharts P →
      ∀ s ∈ S, IsPseudoUniformizer (φ s) → F φ)
    (glue : ∀ {D B C E : Type} [CommRing D] [CommRing B] [CommRing C] [CommRing E]
      [UniformSpace D] [UniformSpace B] [UniformSpace C] [UniformSpace E]
      [IsUniformAddGroup D] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup E]
      [IsTopologicalRing D] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing E]
      [IsHuberRing D] [IsHuberRing B] [IsHuberRing C] [IsHuberRing E]
      [CompleteSpace D] [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
      [T2Space D] [T2Space B] [T2Space C] [T2Space E]
      (φ : A →+* D) (l : D →+* B) (r : D →+* C) (p : B →+* E) (q : C →+* E),
      Continuous φ → Ideal.span {x : D | IsTopologicallyNilpotent x} = ⊤ →
      StrictCut l r p q → ∀ (PE : PairOfDefinition E), UniformCharts PE →
      ∀ s ∈ S, IsPseudoUniformizer (q (r (φ s))) → F (l.comp φ) → F (r.comp φ) → F φ)
    {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D]
    {P : PairOfDefinition D} (hP : UniformCharts P)
    (φ : A →+* D) (hc : Continuous φ)
    {T : Finset A} (ht : T ⊆ S) (h : Ideal.span (φ '' (T : Set A)) = ⊤) :
    F φ := by
  induction T using Finset.induction_on generalizing D with
  | empty =>
    obtain ⟨s, hss⟩ := hne
    have : Subsingleton D := subsingleton_of_zero_eq_one (by
      have h1 := (Ideal.eq_top_iff_one _).mp h
      exact (show (1 : D) = 0 by simpa using h1).symm)
    exact leaf φ hc P hP s hss (isPseudoUniformizer_iff.mpr
      ⟨isUnit_of_subsingleton _, (hs s hss).map hc⟩)
  | @insert s T _ ih =>
    have hD : Ideal.span {x : D | IsTopologicallyNilpotent x} = ⊤ := by
      apply top_unique
      rw [← h]
      apply Ideal.span_mono
      rintro _ ⟨x, hx, rfl⟩
      exact (hs x (ht hx)).map hc
    have hss := ht (Finset.mem_insert_self s T)
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.eq_top_iff_one, Ideal.mem_span_insert] at h
    obtain ⟨c, z, hz, he⟩ := h
    obtain ⟨B, C, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      PB, PC, PE, l, r, p, q, hB, hC, hE, H, hl, y, hy, _⟩ := laurent hD hP (c ^ 2 * φ s)
    have hr : IsPseudoUniformizer (r (φ s)) := by
      refine isPseudoUniformizer_iff.mpr ⟨IsUnit.of_mul_eq_one (r (c ^ 2) * y) ?_,
        ((hs s hss).map hc).map H.cr⟩
      rwa [← mul_assoc, mul_comm (r (φ s)), ← map_mul]
    apply glue φ l r p q hc hD H PE hE s hss (hr.map H.cq)
    · apply ih hB _ (H.cl.comp hc) (Finset.Subset.trans (Finset.subset_insert _ _) ht)
      have hnil : IsTopologicallyNilpotent (l (c * φ s)) := by
        apply (isTopologicallyNilpotent_pow_iff (m := 2) (by decide)).mp
        convert hl.isTopologicallyNilpotent_mul (((hs s hss).map hc).map H.cl) using 1
        rw [← map_pow, ← map_mul, mul_pow, pow_two (φ s), mul_assoc]
      have hu : IsUnit (l z) := by
        rw [show z = 1 - c * φ s by rw [he, add_sub_cancel_left], map_sub, map_one]
        exact hnil.isUnit_one_sub
      rw [RingHom.coe_comp, Set.image_comp, ← Ideal.map_span]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem l hz) hu
    · exact leaf _ (H.cr.comp hc) PC hC s hss hr

end ScottishNine.Analytic
end
