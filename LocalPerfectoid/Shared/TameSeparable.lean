module

public import LocalPerfectoid.Shared.TameIndex
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public section

/-! # Comparing with the union restricted to finite separable extensions -/

namespace ScottishBookTame
open Polynomial IntermediateField

section
variable {K : Type*} [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem tameRat_separable (F : Subfield K) {t z : K} (ht : t ∈ F)
    (ht0 : t ≠ 0) (hz : z ∈ tameRat p t) : IsSeparable F z := by
  have hle : tameRat p t ≤ (separableClosure F K).toSubfield := by
    apply Subfield.closure_le.mpr
    intro x hx
    change x ∈ separableClosure F K
    apply mem_separableClosure_iff.mpr
    rcases hx with (h | ⟨e, _, hc, hu⟩)
    · let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
      let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
      have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := ↥F) (A := K) fun a => by
        rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
      have ha : IsAlgebraic (ZMod p) x := mem_algebraicClosure_iff.mp h
      have hs : IsSeparable (ZMod p) x :=
        PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)
      exact IsSeparable.tower_top F hs
    · have hn := (Fact.out : p.Prime).coprime_iff_not_dvd.mp hc.symm
      have ht' : (⟨t, ht⟩ : F) ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
      apply (separable_X_pow_sub_C' p e (⟨t, ht⟩ : F) hn ht').of_dvd
      apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, aeval_C, hu, sub_eq_zero]
      rfl
  exact mem_separableClosure_iff.mp (hle hz)

end

namespace Model
variable (p : ℕ) [Fact p.Prime]

/-- The same completion is obtained if separability is explicitly required
in addition to the prime-to-p ramification index. -/
theorem completedTame_eq_closure_separable :
    (completedTame p : Set (K p)) = closure
      {z | ∃ L : IntermediateField (baseMap p).fieldRange (K p),
        FiniteDimensional (baseMap p).fieldRange L ∧
        Algebra.IsSeparable (baseMap p).fieldRange L ∧ z ∈ L ∧
        (normIndex (baseMap p).fieldRange L.toSubfield).Coprime p} := by
  apply Set.Subset.antisymm
  · rw [← tame_eq]
    apply closure_mono (s := (tameRat p (t p) : Set (K p)))
    intro z hz
    let F := (baseMap p).fieldRange
    have htF : t p ∈ F := (baseMap p).mem_fieldRange_self (parameter p)
    have ht0 := norm_pos_iff.mp (t_pos p)
    have hs : IsSeparable F z := tameRat_separable p F htF ht0 hz
    have hstage : ∃ L : IntermediateField F (K p), FiniteDimensional F L ∧ z ∈ L ∧
        ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K p, u ^ e = t p ∧
        L.toSubfield ≤ (adjoin (constants p (K p)) ({u} : Set (K p))).toSubfield.topologicalClosure := by
      unfold F
      rw [← base_eq]
      exact exists_finite_stage p ht0 hz
    obtain ⟨L, _, hzL, e, he, hp, u, hu, hle⟩ := hstage
    let D := adjoin F ({z} : Set (K p))
    have hDL : D ≤ L := adjoin_simple_le_iff.mpr hzL
    have hsep : Algebra.IsSeparable F D :=
      (isSeparable_adjoin_iff_isSeparable F (K p)).mpr (by simpa only [Set.forall_mem_singleton])
    refine ⟨D, adjoin.finiteDimensional (tameRat_integral p F htF hz),
      hsep, mem_adjoin_simple_self _ _, ?_⟩
    apply Nat.Coprime.of_dvd_left _ hp
    apply (valueBound_iff_normIndex_dvd (t_pos p) htF (fun _ => base_norm p)
      (L := D.toSubfield) (fun a ha => D.algebraMap_mem ⟨a, ha⟩) he).mp
    exact fun x hx => (stage_values p (t p) (t_pos p) (t_lt p) he hu).closure
      (t p) x (hle (hDL hx))
  · rw [completedTame_eq_closure_index p]
    apply closure_mono
    rintro z ⟨L, hL, _, hz, hp⟩
    exact ⟨L, hL, hz, hp⟩

end Model
end ScottishBookTame
