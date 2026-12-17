module

public import LocalPerfectoid.Questions.Q02.RootObstruction
public import LocalPerfectoid.Questions.Q02.GraphExact

/-!
# A finite calculation suffices for the local graph comparison

Suppose X and Y are dense additive subgroups of the two series rings
(e.g. finite sums of toric monomials times powers of the series variable).
A controlled reduction on Y and cancellation on X suffice for bijectivity
after completion. No continuity or linearity of the chosen finite lifts is
needed. The error estimate uses the lower bound on the target relation.
-/

@[expose] public section
namespace ScottishBook.Question02.Graph

open IsUltrametricDist
open ScottishBook.Question02.Carry

variable {E F : Type*} [NormedCommRing E] [NormedCommRing F]
  [IsUltrametricDist E] [IsUltrametricDist F] {φ : E →+* F} {u : E} {v : F}

/-- The finite part of the shift-and-telescope calculation. The equalities
are tested inside the two dense subgroups. -/
structure Reduction (φ : E →+* F) (u : E) (v : F) (X : AddSubgroup E) (Y : AddSubgroup F) :
    Prop where
  denseX : Dense (X : Set E)
  denseY : Dense (Y : Set F)
  maps : ∀ x ∈ X, φ x ∈ Y
  stable : ∀ y ∈ Y, v * y ∈ Y
  lift : ∀ y ∈ Y, ∃ x ∈ X, ‖x‖ ≤ ‖y‖ ∧ v ∣ φ x - y
  cancel : ∀ x ∈ X, v ∣ φ x → u ∣ x

namespace Reduction

variable {X : AddSubgroup E} {Y : AddSubgroup F} (H : Reduction φ u v X Y)
include H

theorem injective (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hu : IsClosed (Ideal.span {u} : Set E)) (he : φ u = v) :
    Function.Injective (Square.reduce φ he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Square.reduce_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change x ∈ (Ideal.span {u} : Set E)
  rw [← hu.closure_eq]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := Metric.mem_closure_iff.mp (H.denseX x) ε hε
  obtain ⟨b, hb, hb'⟩ := H.denseY.exists_mem_open
    (isOpen_lt (show Continuous (fun b ↦ ‖v * y - v * b‖) from
      (continuous_const.sub (continuous_const.mul continuous_id)).norm)
      continuous_const) ⟨y, by simpa using hε⟩
  have herr : ‖φ a - v * b‖ < ε := by
    apply triangle_lt (y := φ x)
    · rw [← map_sub]
      apply (hφ _).trans_lt
      rw [norm_sub_rev, ← dist_eq_norm]
      exact ha'
    · rw [hy]
      exact hb'
  obtain ⟨a', ha'', hn, hd⟩ := H.lift _ (Y.sub_mem (H.maps a ha) (H.stable b hb))
  have hd' : v ∣ φ (a - a') := by
    rw [map_sub]
    obtain ⟨z, hz⟩ := hd
    refine ⟨b - z, ?_⟩
    rw [mul_sub, ← hz]
    abel
  refine ⟨a - a', Ideal.mem_span_singleton.mpr (H.cancel _ (X.sub_mem ha ha'') hd'), ?_⟩
  rw [dist_eq_norm]
  apply triangle_lt (y := a) (by rwa [← dist_eq_norm])
  rw [sub_sub_cancel]
  exact hn.trans_lt herr

theorem surjective [CompleteSpace E] [CompleteSpace F]
    (hc : Continuous φ) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hv : ∀ y, ‖y‖ ≤ ‖v * y‖) (he : φ u = v) :
    Function.Surjective (Square.reduce φ he) := by
  let := ultra_prod (B := E) (C := F)
  let d : E × F →+ F := {
    toFun := fun z ↦ φ z.1 - v * z.2
    map_zero' := by simp
    map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; abel }
  have hd : Continuous d := (hc.comp continuous_fst).sub (continuous_const.mul continuous_snd)
  have approx (y : F) : ∃ z, ‖z‖ ≤ (1 : ℝ) * ‖y‖ ∧ ‖y - d z‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy], by simp [hy]⟩
    have hp := norm_pos_iff.mpr hy
    obtain ⟨b, hb, hb'⟩ := Metric.mem_closure_iff.mp (H.denseY y) (1 / 2 * ‖y‖) (by positivity)
    rw [dist_eq_norm] at hb'
    have hbn : ‖b‖ ≤ ‖y‖ := by
      have hby : ‖b - y‖ ≤ ‖y‖ := by
        rw [norm_sub_rev]
        exact hb'.le.trans (mul_le_of_le_one_left hp.le (by norm_num))
      simpa using (norm_add_le_max (b - y) y).trans (max_le hby le_rfl)
    obtain ⟨a, -, han, c, hc'⟩ := H.lift b hb
    refine ⟨(a, c), ?_, ?_⟩
    · rw [Prod.norm_mk, one_mul]
      apply max_le (han.trans hbn)
      apply (hv c).trans
      rw [← hc', sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (max_le ((hφ _).trans (han.trans hbn))
        (by rwa [norm_neg]))
    · change ‖y - (φ a - v * c)‖ ≤ _
      rw [← hc', sub_sub_cancel]
      exact hb'.le
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨a, b⟩, hab, -⟩ := Carry.lift d hd zero_le_one (by norm_num) (by norm_num) approx y
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [Square.reduce_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  change φ a - v * b = y at hab
  exact ⟨b, by rw [← hab, sub_sub_cancel]⟩

end Reduction
end ScottishBook.Question02.Graph
end
