module

public import LocalPerfectoid.Shared.TameField

@[expose] public section

/-! # Finite extensions containing individual tame rational expressions -/

open IntermediateField
namespace ScottishBookTame

variable {K : Type*} [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- A tame rational expression is integral over every subfield containing the parameter. -/
theorem tameRat_integral (F : Subfield K) {t z : K} (ht : t ∈ F)
    (hz : z ∈ tameRat p t) : IsIntegral F z := by
  have hle : tameRat p t ≤ (algebraicClosure F K).toSubfield := by
    apply Subfield.closure_le.mpr
    intro x hx
    change x ∈ algebraicClosure F K
    apply mem_algebraicClosure_iff'.mpr
    rcases hx with (h | ⟨e, he, _, hu⟩)
    · by_cases h0 : x = 0
      · rw [h0]; exact isIntegral_zero
      obtain ⟨n, hn, hpow⟩ := (finite_order_constant p h h0).exists_pow_eq_one
      apply IsIntegral.of_pow hn
      rw [hpow]
      exact isIntegral_one
    · apply IsIntegral.of_pow he
      rw [hu]
      exact isIntegral_algebraMap (x := (⟨t, ht⟩ : F))
  exact mem_algebraicClosure_iff'.mp (hle hz)

/-- Each element already belongs to a finite extension of the completed
rational function field, inside a stage with one tame denominator. -/
theorem exists_finite_stage [IsAlgClosed K] {t z : K} (ht : t ≠ 0) (hz : z ∈ tameRat p t) :
    let F := (Subfield.closure ({t} : Set K)).topologicalClosure
    ∃ L : IntermediateField F K, FiniteDimensional F L ∧ z ∈ L ∧
      ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K, u ^ e = t ∧
        L.toSubfield ≤ (adjoin (constants p K) ({u} : Set K)).toSubfield.topologicalClosure := by
  intro F
  have htF : t ∈ F := (Subfield.le_topologicalClosure _) (Subfield.subset_closure
    (Set.mem_singleton t))
  obtain ⟨e, he, hp, u, hu, hzu⟩ := tameRat_stage p ht hz
  let A := (adjoin (constants p K) ({u} : Set K)).toSubfield
  have htA : t ∈ A := hu ▸ A.pow_mem (mem_adjoin_simple_self _ _) e
  have hF : F ≤ A.topologicalClosure := by
    apply Subfield.topologicalClosure_minimal
    · exact Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (A.le_topologicalClosure htA))
    · exact A.isClosed_topologicalClosure
  let B : IntermediateField F K := A.topologicalClosure.toIntermediateField (fun x => hF x.property)
  refine ⟨adjoin F ({z} : Set K), adjoin.finiteDimensional (tameRat_integral p F htF hz),
    mem_adjoin_simple_self _ _, e, he, hp, u, hu, ?_⟩
  change adjoin F ({z} : Set K) ≤ B
  exact adjoin_simple_le_iff.mpr (A.le_topologicalClosure hzu)

end ScottishBookTame
