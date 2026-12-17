module

public import LocalPerfectoid.Questions.Q39.Prism

/-! # Integral homotopies between different choices of product generators -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine

variable {R α β : Type*} [CommRing R] {k : ℕ}

/-- The missing factor of the target ideal comes from multiplying the
extra source factor by the common coefficient at the changed row. -/
theorem integral_prism [DecidableEq β] {f : α → R} {t : β → R}
    (p : β → α) (u : β → R) (a a' : α) (b : β) (c : R)
    (J H : Ideal R) (hc : c ∈ H) (hu : ∀ i, u i ∈ J)
    (hJ : Ideal.span (Set.range f) * H ≤ J)
    (ht : Ideal.span (Set.range f) * J ≤ Ideal.span (Set.range t))
    {x : Cochains R α (k + 2)} (hx : x ∈ terms f 1 (k + 2)) :
    c • differential (delta b) k (pull p (Function.update u b 0) k
      (insertFirst a' (insertFirst a x))) ∈ terms t 1 (k + 1) := by
  refine ⟨(((hx.1.insert a).insert a').pullback _ _).diff _ |>.smul c, ?_⟩
  let I := Ideal.span (Set.range f)
  let v := Function.update u b 0
  have hv (i) : v i ∈ J := by
    by_cases he : i = b
    · subst i; simp [v]
    · rw [show v i = u i from Function.update_of_ne he ..]
      exact hu i
  intro y
  rw [Pi.smul_apply, smul_eq_mul, differential_apply, Finset.mul_sum, Nat.mul_one]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_left_comm, pull_apply]
  apply Ideal.mul_mem_left
  let z := y ∘ i.succAbove
  have hm : (∏ j, v (z j)) ∈ J ^ k := by
    simpa using (Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ ↦ J)
      (x := fun j ↦ v (z j)) fun j _ ↦ hv _)
  have hz : insertFirst a' (insertFirst a x) (p ∘ z) ∈ I ^ (k + 2) := by
    simpa only [Nat.mul_one, I, insertFirst] using hx.2 (Fin.cons a (Fin.cons a' (p ∘ z)))
  have hind : H * (J ^ k * I ^ (k + 2)) ≤ Ideal.span (Set.range t) ^ (k + 1) := by
    calc
      _ = (I * J) ^ k * (I * (I * H)) := by
        rw [mul_pow, pow_add, pow_two, ← mul_assoc (J ^ k), mul_comm (J ^ k) (I ^ k)]
        ac_rfl
      _ ≤ (I * J) ^ k * (I * J) :=
        Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl hJ)
      _ ≤ _ := by
        rw [← pow_succ]
        exact Ideal.pow_right_mono ht _
  exact hind (Ideal.mul_mem_mul hc (Ideal.mul_mem_mul hm hz))

/-- Independence of all row choices in cohomology. The coordinate pairs
may be unrelated at distinct indices. The hypotheses control every mixed
choice during the finite induction. -/
theorem compare_rows [Finite β] (f : α → R) (t : β → R) (p q : β → α)
    (u v c : β → R) (J H : Ideal R)
    (hu : ∀ i, u i = f (q i) * c i) (hv : ∀ i, v i = f (p i) * c i)
    (hc : ∀ i, c i ∈ H) (ht : ∀ i, t i = f (p i) * u i)
    (hJ : Ideal.span (Set.range f) * H ≤ J)
    (htJ : Ideal.span (Set.range f) * J ≤ Ideal.span (Set.range t))
    {x : Cochains R α (k + 2)} (hx : x ∈ terms f 1 (k + 2)) (hd : differential f _ x = 0) :
    ∃ y ∈ terms t 1 (k + 1), differential t _ y = pull q v _ x - pull p u _ x := by
  classical
  let _ := Fintype.ofFinite β
  let P (s : Finset β) (i : β) := if i ∈ s then q i else p i
  let V (s : Finset β) (i : β) := if i ∈ s then v i else u i
  have hm (a : α) (i : β) : f a * c i ∈ J :=
    hJ (Ideal.mul_mem_mul (Ideal.subset_span ⟨a, rfl⟩) (hc i))
  have hs (s : Finset β) : ∃ y ∈ terms t 1 (k + 1),
      differential t _ y = pull (P s) (V s) _ x - pull p u _ x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Submodule.zero_mem _, by simp [P, V]⟩
    | @insert i s hi ih =>
      obtain ⟨y, hy, he⟩ := ih
      have h₁ (a) : t a = f (P s a) * V s a := by
        by_cases ha : a ∈ s
        · simp only [P, V, ite_eq_left ha, ht, hu, hv]
          ac_rfl
        · simpa [P, V, ha] using ht a
      have h₂ (a) (ha : a ≠ i) :
          P s a = P (insert i s) a ∧ V s a = V (insert i s) a := by simp [P, V, ha]
      have h₃ : V s i = f (P (insert i s) i) * c i := by simp [P, V, hi, hu]
      have h₄ : V (insert i s) i = f (P s i) * c i := by simp [P, V, hi, hv]
      have hm' (a) : V s a ∈ J := by
        unfold V
        split
        · rw [hv]; exact hm _ _
        · rw [hu]; exact hm _ _
      have e := change_row f t (P s) (P (insert i s)) (V s) (V (insert i s))
        i (c i) h₁ h₂ h₃ h₄ hx.1 hd
      have hz := integral_prism (t := t) (P s) (V s) (P s i) (P (insert i s) i)
        i (c i) J H (hc i) hm' hJ htJ hx
      exact ⟨_, Submodule.add_mem _ hz hy, by rw [map_add, e, he, sub_add_sub_cancel]⟩
  simpa [P, V] using hs Finset.univ

end ScottishThirtyNine
end
