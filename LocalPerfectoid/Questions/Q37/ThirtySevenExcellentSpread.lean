module
public import LocalPerfectoid.Questions.Q37.ThirtySevenExcellentAlgebra
public import TauCeti.RingTheory.RegularLocalRing.Locus
public import TauCeti.RingTheory.RegularLocalRing.OfQuotient
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import TauCeti.RingTheory.Localization.Ideal
public import TauCeti.RingTheory.KrullDimension.Quotient
public section
open TensorProduct TauCeti.Excellence IsLocalRing
open scoped nonZeroDivisors
namespace ScottishThirtySeven

/-- A generating tuple for a localized prime works on a neighborhood of the prime. -/
theorem spread_p {R : Type} [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] :
    ∃ a ∉ p, ∀ (q : Ideal R) [q.IsPrime], a ∉ q →
      (p.map (algebraMap R (Localization.AtPrime q))).spanFinrank ≤
        (maximalIdeal (Localization.AtPrime p)).spanFinrank := by
  let B := Localization.AtPrime p
  obtain ⟨s, hs, he⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (maximalIdeal B).fg_of_isNoetherianRing
  choose t ht using fun x : B => IsLocalization.surj p.primeCompl x
  let F := (fun x : B ↦ (t x).1) '' (s : Set B)
  let I := Ideal.span F
  have hIp : I ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ maximalIdeal B := he ▸ Submodule.subset_span hx
    change (t x).1 ∈ p
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff B p, ← ht]
    exact (maximalIdeal B).mul_mem_right _ hx'
  have hpI : p.map (algebraMap R B) ≤ I.map (algebraMap R B) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal, ← he]
    apply Submodule.span_le.mpr
    intro x hx
    change x ∈ I.map (algebraMap R B)
    rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units B (t x).2), ht]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_image_of_mem _ hx))
  obtain ⟨a, ha, h⟩ := Ideal.exists_mem_map_le_of_map_le (M := p.primeCompl)
    p.fg_of_isNoetherianRing B hpI
  refine ⟨a, ha, fun q _ haq => ?_⟩
  have hq : p.map (algebraMap R (Localization.AtPrime q)) =
      I.map (algebraMap R (Localization.AtPrime q)) :=
    le_antisymm (h _ (IsLocalization.map_units _ (⟨a,haq⟩ : q.primeCompl))) (Ideal.map_mono hIp)
  rw [hq, ← hs]
  exact (Ideal.spanFinrank_map_le_of_fg _ I.fg_of_isNoetherianRing).trans <|
    (Submodule.spanFinrank_span_le_ncard_of_finite (s := F) (s.finite_toSet.image _)).trans <|
      (Set.ncard_image_le s.finite_toSet).trans (Set.ncard_coe_finset s).le

end ScottishThirtySeven
