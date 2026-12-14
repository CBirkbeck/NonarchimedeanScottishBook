module

public import LocalPerfectoid.Questions.Q35.GluedDiscGauss
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Arbitrarily large separated sets in a nonarchimedean algebraically closed field

If finitely many unit vectors have already been chosen, solve
`X * ∏ (X - a) = 1` to find a new one avoiding all their residue classes.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction.GluedDisc
open Polynomial

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]

structure Data where
  π : K
  pos : 0 < ‖π‖
  small : ‖π‖ < 1
  S : ℕ → Finset K
  size : ∀ i, ∀ a ∈ S i, ‖a‖ = ‖π‖
  sep : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → ‖a - b‖ = ‖π‖
  count : ∀ i, (S i).card = 2 * (i + 1)

variable {K} [IsAlgClosed K]

theorem avoid (T : Finset K) (hT : ∀ a ∈ T, ‖a‖ = 1) :
    ∃ x : K, ‖x‖ = 1 ∧ ∀ a ∈ T, ‖x - a‖ = 1 := by
  classical
  let p : K[X] := X * ∏ a ∈ T, (X - C a)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (p - C 1) (by
    intro h
    have h' := natDegree_eq_of_degree_eq_some (n := 0) h
    rw [natDegree_sub_C, show p = X * ∏ a ∈ T, (X - C a) from rfl,
      natDegree_X_mul (monic_prod_X_sub_C (fun a : K => a) T).ne_zero] at h'
    exact Nat.succ_ne_zero _ h')
  have he : x * ∏ a ∈ T, (x - a) = 1 := by
    simpa [Polynomial.IsRoot, p, eval_prod, sub_eq_zero] using hx
  have hg := congrArg norm he
  rw [norm_one, norm_mul, norm_prod] at hg
  have hx1 : ‖x‖ ≤ 1 := by
    by_contra! h
    have hl : 1 ≤ ∏ a ∈ T, ‖x-a‖ := by
      apply Finset.one_le_prod₀
      intro a ha
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
        rw [norm_neg, hT a ha]; exact h.ne')]
      exact h.le.trans (le_max_left _ _)
    exact h.not_ge ((le_mul_of_one_le_right (norm_nonneg _) hl).trans hg.le)
  have hd (a : K) (ha : a ∈ T) : ‖x - a‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hx1 (by rw [norm_neg, hT a ha]))
  have hxu : ‖x‖ = 1 :=
    le_antisymm hx1 (hg.ge.trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hd)))
  rw [hxu, one_mul] at hg
  refine ⟨x,hxu,fun a ha => le_antisymm (hd a ha) (hg.ge.trans ?_)⟩
  rw [← Finset.prod_erase_mul _ _ ha]
  exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun b hb => hd b (Finset.mem_of_mem_erase hb)))

theorem unitPoints (n : ℕ) :
    ∃ T : Finset K, T.card = n ∧ (∀ a ∈ T, ‖a‖ = 1) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ‖a - b‖ = 1) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨T, hc, ht, hd⟩ := ih
    obtain ⟨x,hx,h⟩ := avoid T ht
    have hxt : x ∉ T := by
      intro hx'
      simpa using h x hx'
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hxt, hc], ?_, ?_⟩
    · simpa [Finset.forall_mem_insert] using And.intro hx ht
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|haT
      · exact h b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
      rcases Finset.mem_insert.mp hb with rfl|hb
      · rw [norm_sub_rev]
        exact h a haT
      · exact hd a haT b hb hab

noncomputable def Data.ofAlgClosed (π : K) (pos : 0 < ‖π‖) (small : ‖π‖ < 1) :
    Data K := by
  classical
  choose T hc ht hd using (unitPoints (K := K))
  have hinj := mul_right_injective₀ (norm_pos_iff.mp pos)
  refine ⟨π, pos, small, fun i => (T (2 * (i+1))).image (π * ·), ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    rw [norm_mul, ht _ _ hx, mul_one]
  · intro i a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    rw [← mul_sub, norm_mul, hd _ _ hx _ hy (fun h => hab (congrArg (π * ·) h)), mul_one]
  · intro i
    rw [Finset.card_image_of_injective _ hinj, hc]

end LocalPerfectoid.ScottishBook.Obstruction.GluedDisc
