module

public import LocalPerfectoid.Questions.Q20.AlgebraicCuts
public import LocalPerfectoid.Questions.Q20.Polarization

/-! # Integer multiples of tuples supported over a radical ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Collision Descent
open scoped Classical

variable {P Λ : Type} [CommRing P] (t : Λ → P)

private def zeroPoint : Option Λ → P
  | none => 0
  | some i => t i

private def shiftPoint : (Option Λ → P) →ₗ[P] (Λ → P) where
  toFun z i := z (some i) - z none
  map_add' := by intros; funext; exact add_sub_add_comm _ _ _ _
  map_smul' := by
    intro a z
    funext i
    exact (smul_sub a (z (some i)) (z none)).symm

private theorem shift_mem {z : Option Λ → P} (hz : z ∈ collision (zeroPoint t)) :
    shiftPoint z ∈ (collision t).toSubmodule := by
  intro i j
  change z (some i) - z none - (z (some j) - z none) ∈ _
  rw [sub_sub_sub_cancel_right]
  exact hz (some i) (some j)

private theorem sat_add {N : Submodule P (Λ → P)} {z w : Λ → P}
    (hz : ∃ n : ℕ, 0 < n ∧ (n : P) • z ∈ N)
    (hw : ∃ n : ℕ, 0 < n ∧ (n : P) • w ∈ N) :
    ∃ n : ℕ, 0 < n ∧ (n : P) • (z + w) ∈ N := by
  obtain ⟨n, hn, hz⟩ := hz
  obtain ⟨m, hm, hw⟩ := hw
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [Nat.cast_mul, smul_add, mul_smul, mul_comm (m : P) n, mul_smul]
  exact N.add_mem (N.smul_mem _ hz) (N.smul_mem _ hw)

private theorem cut_mul (u : Finset (Option Λ)) (a b : P) :
    (shiftPoint (piece u (a * b)) : Λ → P) = a • shiftPoint (piece u b) := by
  have he : piece u (a * b) = a • piece u b := by
    funext i
    by_cases hi : i ∈ u <;> simp [piece, hi]
  rw [he, map_smul]

variable [Fintype Λ]

private theorem crossing_mem {K : Λ → Λ → Ideal P} {u : Finset Λ} {a : P}
    (ha : a ∈ crossing K u) (i : Λ) (hi : i ∈ u) (j : Λ) (hj : j ∉ u) :
    a ∈ K i j := (mem_cross _).mp ha i hi j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)

variable (hP : ∀ J : Ideal P, J.IsRadical → J * J = J)
    (hS : ∀ J : Ideal P, J.IsRadical → SwanSeminormal (P ⧸ J))

include hP hS

/-- The auxiliary zero coordinate ensures that even constant elementary
tuples have the required coefficients. -/
theorem collision_multiple (I : Ideal P) (hi : I.radical ≤ intSat I)
    (ht : ∀ i, t i ∈ I.radical) :
    ∃ n : ℕ, 0 < n ∧ (n : P) • t ∈ I • (collision t).toSubmodule := by
  let N := I • (collision t).toSubmodule
  let Q (z : Option Λ → P) := ∃ n : ℕ, 0 < n ∧ (n : P) • shiftPoint z ∈ N
  have h0 : Q 0 := ⟨1, by decide, by rw [map_zero, smul_zero]; exact N.zero_mem⟩
  have hadd (f g : Option Λ → P) (hf : Q f) (hg : Q g) : Q (f + g) := by
    unfold Q
    rw [map_add]
    exact sat_add hf hg
  have he : shiftPoint (zeroPoint t) = t := by
    funext i
    exact sub_zero _
  change ∃ n : ℕ, 0 < n ∧ (n : P) • t ∈ N
  rw [← he]
  apply algebraic_cuts hS (rootIdeal (zeroPoint t)) (rootIdeal_rad _)
    (rootIdeal_symm _) (rootIdeal_triangle _ hS) (zeroPoint t)
    (fun _ _ ↦ Ideal.le_radical (Ideal.mem_span_singleton_self _)) Q h0 hadd
  intro u a ha
  let L := crossing (rootIdeal (zeroPoint t)) u
  by_cases h : ∃ i ∈ u, ∃ j, j ∉ u
  · obtain ⟨i, hui, j, huj⟩ := h
    have hmem := crossing_mem ha i hui j huj
    have ht' : ∀ i, zeroPoint t i ∈ I.radical := by
      rintro (_ | i)
      · exact Ideal.zero_mem _
      · exact ht i
    have hJ : a ∈ I.radical := by
      apply I.radical_isRadical
      apply Ideal.radical_mono _ hmem
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (I.radical.sub_mem (ht' i) (ht' j))
    have hed := hP (I.radical ⊓ L)
      (I.radical_isRadical.inf (crossing_rad (rootIdeal_rad _) _))
    have hmul : a ∈ I.radical • L := by
      have hsub : (I.radical ⊓ L) * (I.radical ⊓ L) ≤ I.radical * L :=
        mul_le_mul' inf_le_left inf_le_right
      rw [hed] at hsub
      exact hsub (show a ∈ I.radical ⊓ L from ⟨hJ, ha⟩)
    refine Submodule.smul_induction_on (p := fun b ↦ Q (piece u b)) hmul ?_ ?_
    · intro x hx b hb
      obtain ⟨n, hn, hx'⟩ := hi hx
      refine ⟨n, hn, ?_⟩
      rw [smul_eq_mul, cut_mul, ← mul_smul]
      exact Submodule.smul_mem_smul hx' (shift_mem t (cut_mem (zeroPoint t) u hb))
    intro x y hx hy
    have ee : piece u (x + y) = piece u x + piece u y := by
      funext i
      by_cases hi : i ∈ u <;> simp [piece, hi]
    rw [ee]
    exact hadd _ _ hx hy
  · have hz : (shiftPoint (piece u a) : Λ → P) = 0 := by
      funext i
      change piece u a (some i) - piece u a none = 0
      have hn : some i ∈ u ↔ none ∈ u := by
        constructor
        · intro hi
          exact by_contra fun hh ↦ h ⟨_, hi, none, hh⟩
        · intro hi
          exact by_contra fun hh ↦ h ⟨_, hi, some i, hh⟩
      by_cases h0 : none ∈ u <;> simp [piece, hn, h0]
    exact ⟨1, by decide, by rw [hz, smul_zero]; exact N.zero_mem⟩

end ScottishTwenty.Ordinary
end
