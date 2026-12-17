module

public import LocalPerfectoid.Questions.Q39.ThirtyNine

/-!
# Comparing numerator maps one target index at a time

Changing the choice at one index has a homotopy obtained by inserting
two source indices and wedging with the coordinate at the changed index.
No ordering of tuples and no division by factorials are required.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine

variable {R α β : Type*} [CommRing R] {k : ℕ}

private lemma ins_sub (a : α) (x y : Cochains R α (k + 1)) :
    insertFirst a (x - y) = insertFirst a x - insertFirst a y := rfl

private lemma ins_scale (a : α) (r : R) (x : Cochains R α (k + 1)) :
    insertFirst a (r • x) = r • insertFirst a x := rfl

private lemma ins_pull (p : β → α) (u : β → R) (x : Cochains R α (k + 1)) (a : β) :
    insertFirst a (pull p u (k + 1) x) = u a • pull p u k (insertFirst (p a) x) := by
  funext t
  have eq : p ∘ Fin.cons a t = Fin.cons (p a) (p ∘ t) :=
    funext (Fin.cases (by simp) fun i ↦ by simp)
  simp only [insertFirst, pull_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc, eq, Pi.smul_apply, smul_eq_mul]

omit [CommRing R] in
private lemma ins_ext {x y : Cochains R β (k + 1)}
    (h : ∀ a, insertFirst a x = insertFirst a y) : x = y := by
  funext t
  rw [← Fin.cons_self_tail t]
  exact congrFun (h _) _

section Row
variable [DecidableEq β]

def delta (b : β) (a : β) : R := if a = b then 1 else 0

/-- Deleting one row of a weighted substitution. The value of the
index map at the deleted row is irrelevant. -/
theorem delete_row (b : β) (p q : β → α) (u v : β → R)
    (h : ∀ a, a ≠ b → p a = q a ∧ u a = v a) (hz : v b = 0)
    {x : Cochains R α (k + 1)} (hx : Alternates x) :
    pull p u (k + 1) x - pull q v (k + 1) x =
      u b • differential (delta b) k (pull q v k (insertFirst (p b) x)) := by
  induction k with
  | zero =>
    apply ins_ext
    intro a
    rw [ins_sub, ins_pull, ins_pull]
    funext t
    by_cases he : a = b
    · subst a
      simp [hz, insertFirst, pull_apply, differential_apply, delta, Subsingleton.elim
        (p ∘ t) (q ∘ t)]
    · obtain ⟨hp, hu⟩ := h a he
      simp [hp, hu, insertFirst, pull_apply, differential_apply, delta, he, Subsingleton.elim
        (p ∘ t) (q ∘ t)]
  | succ k ih =>
    apply ins_ext
    intro a
    rw [ins_sub, ins_pull, ins_pull, ins_scale, contraction, ins_pull]
    rw [Alternates] at hx
    by_cases he : a = b
    · subst a
      have heq := ih (hx.1 (p b))
      rw [hx.2.1, map_zero, map_zero, smul_zero, sub_eq_zero] at heq
      simp [heq, delta, hz]
    · obtain ⟨hp, hu⟩ := h a he
      have heq := ih (hx.1 (p a))
      rw [← hu, ← hp, ← smul_sub, heq, hx.2.2 (p b) (p a)]
      rw [show delta b a = (0 : R) by simp [delta, he], zero_smul, map_neg, smul_neg, map_neg,
        zero_sub, neg_neg, map_smul, smul_comm]

end Row

private theorem diff_add (v w : β → R) (x : Cochains R β k) :
    differential (v + w) k x = differential v k x + differential w k x := by
  funext t
  simp [differential_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem diff_scale (r : R) (v : β → R) (x : Cochains R β k) :
    differential (r • v) k x = r • differential v k x := by
  funext t
  simp only [differential_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl

private theorem anticommute (v w : β → R) (x : Cochains R β k) :
    differential v _ (differential w _ x) = -differential w _ (differential v _ x) := by
  have e := differential_squared (v + w) x
  rw [diff_add, diff_add, map_add, map_add, differential_squared, differential_squared,
    zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

/-- The sign is fixed by the order of the two insertions. -/
theorem two_insertions (f : α → R) (a b : α) (x : Cochains R α (k + 2))
    (hc : differential f _ x = 0) :
    differential f _ (insertFirst b (insertFirst a x)) =
      f b • insertFirst a x - f a • insertFirst b x := by
  have h := congrArg (fun z ↦ insertFirst b (insertFirst a z)) hc
  rw [contraction, ins_sub, ins_scale, contraction] at h
  change _ = 0 at h
  rw [sub_eq_zero] at h
  rw [h, sub_sub_cancel]

section Change
variable [DecidableEq β]

private theorem wedge (v t : β → R) (b : β)
    (hv : ∀ a, a ≠ b → v a = t a) (hz : v b = 0) (x : Cochains R β k) :
    differential t _ (differential (delta b) _ x) =
      -differential (delta b) _ (differential v _ x) := by
  have he : t = v + (t b) • delta b := by
    funext a
    by_cases ha : a = b
    · subst a; simp [delta, hz]
    · simp [delta, ha, hv a ha]
  rw [he, diff_add, diff_scale, differential_squared, smul_zero, add_zero, anticommute]

/-- Two choices above a single target index differ by a boundary.
This formula is over any commutative ring, including characteristic two. -/
theorem change_row (f : α → R) (t : β → R) (p q : β → α) (u v : β → R)
    (b : β) (c : R) (ht : ∀ a, t a = f (p a) * u a)
    (h : ∀ a, a ≠ b → p a = q a ∧ u a = v a)
    (hu : u b = f (q b) * c) (hv : v b = f (p b) * c)
    {x : Cochains R α (k + 2)} (hx : Alternates x) (hc : differential f _ x = 0) :
    differential t _ (c • differential (delta b) k
      (pull p (Function.update u b 0) k (insertFirst (q b) (insertFirst (p b) x)))) =
        pull q v _ x - pull p u _ x := by
  let r := Function.update u b 0
  have hz : r b = 0 := Function.update_self ..
  have hr (a) (ha : a ≠ b) : r a = u a := Function.update_of_ne ha ..
  have h₁ := delete_row b p p u r (fun a ha ↦ ⟨rfl, (hr a ha).symm⟩) hz hx
  have h₂ := delete_row b q p v r (fun a ha ↦
    ⟨(h a ha).1.symm, (h a ha).2.symm.trans (hr a ha).symm⟩) hz hx
  let w := fun a ↦ f (p a) * r a
  have hw : w b = 0 := by simp [w, hz]
  have he (a) (ha : a ≠ b) : w a = t a := by rw [ht]; simp [w, hr a ha]
  change differential t _ (c • differential (delta b) k
    (pull p r k (insertFirst (q b) (insertFirst (p b) x)))) = _
  rw [map_smul, wedge w t b he hw, differential_pull p r f w (fun _ ↦ rfl),
    two_insertions f _ _ _ hc, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    neg_sub, smul_sub, ← mul_smul, ← mul_smul, mul_comm c, mul_comm c, ← hv, ← hu,
    ← h₁, ← h₂, sub_sub_sub_cancel_right]

end Change
end ScottishThirtyNine
end
