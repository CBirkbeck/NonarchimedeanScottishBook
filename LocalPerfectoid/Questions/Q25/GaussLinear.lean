module

public import LocalPerfectoid.Questions.Q25.RankClear

/-! # Generic rank via clearing a single scalar denominator -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti Module

variable {R S F L : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [Algebra F L]
    [IsScalarTower R F L] [IsScalarTower R S L]

theorem independent_le {I : Type} [Fintype I] [Module.Finite F L] (v : I → S)
    (hv : Independent (algebraMap R S) v) :
    Fintype.card I ≤ Module.finrank F L := by
  have hli : LinearIndependent F (fun i ↦ algebraMap S L (v i)) := by
    refine Fintype.linearIndependent_iff.mpr (fun z hz i ↦ ?_)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) z
    choose a ha using hb
    have h (j) : algebraMap R F (a j) = algebraMap R F b * z j :=
      (ha j).trans (Algebra.smul_def _ _)
    have hn : ∑ j, algebraMap R S (a j) * v j = 0 := by
      apply IsFractionRing.injective S L
      simp only [map_sum, map_mul, map_zero, ← IsScalarTower.algebraMap_apply R S L,
        IsScalarTower.algebraMap_apply R F L, h, mul_assoc]
      simpa only [Algebra.smul_def, Finset.mul_sum, mul_zero] using
        congrArg (fun x ↦ algebraMap F L (algebraMap R F b) * x) hz
    apply mul_left_cancel₀ (IsLocalization.map_units F b).ne_zero
    rw [← h, hv _ hn i, map_zero, mul_zero]
  exact hli.fintype_card_le_finrank

theorem no_larger [Module.Finite F L] (w : Option (Fin (Module.finrank F L)) → S) :
    ¬ Independent (algebraMap R S) w := by
  intro hw
  have h := independent_le (L := L) (F := F) w hw
  rw [Fintype.card_option, Fintype.card_fin] at h
  omega

theorem lift_fraction [IsDomain R] [Module.Finite R S] (z : L) :
    ∃ b : R, b ≠ 0 ∧ ∃ a : S, algebraMap S L a = algebraMap R L b * z := by
  obtain ⟨x, d, hd, rfl⟩ := IsFractionRing.div_surjective S z
  obtain ⟨b, hb, u, hu⟩ :=
    (Algebra.IsIntegral.isIntegral (R := R) d).isAlgebraic.exists_ne_zero_dvd hd
  have hne : algebraMap S L d ≠ 0 := (IsLocalization.map_units L ⟨d, hd⟩).ne_zero
  refine ⟨b, hb, x * u, ?_⟩
  rw [IsScalarTower.algebraMap_apply R S L, hu, map_mul, map_mul, mul_comm (algebraMap S L d),
    mul_assoc, mul_div_cancel₀ _ hne, mul_comm]

end ScottishTwentyFive.Eventual.Stable
end
