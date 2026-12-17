module

public import LocalPerfectoid.Questions.Q39.IntegralPrism

/-! # Product refinements at denominator one -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine

variable {R α β : Type*} [CommRing R] {k : ℕ}

/-- A boundary on a factored list gives a boundary on the full product list,
even if the factored list itself is not a full product. -/
theorem full_product [Finite α] [Finite β] (f : α → R) (g : β → R)
    (p : β → α) (c : β → R) (hg : ∀ b, g b = f (p b) * c b)
    (hJ : Ideal.span (Set.range f) * Ideal.span (Set.range c) ≤ Ideal.span (Set.range g))
    (w : R) {x : Cochains R α (k + 2)} (hx : x ∈ terms f 1 (k + 2))
    (hd : differential f _ x = 0) {y : Cochains R β (k + 1)} (hy : y ∈ terms g 1 (k + 1))
    (he : differential g _ y = w • pull p c _ x) :
    ∃ z ∈ terms (combine f g) 1 (k + 1), differential (combine f g) _ z =
      w • productPull f g 1 1 _ x := by
  let v (a : α × β) := f a.1 * c a.2
  obtain ⟨z, hz, h⟩ := compare_rows f (combine f g) Prod.fst (fun a ↦ p a.2)
    (fun a ↦ g a.2) v (fun a ↦ c a.2) (Ideal.span (Set.range g))
    (Ideal.span (Set.range c)) (fun a ↦ hg a.2) (fun _ ↦ rfl)
    (fun a ↦ Ideal.subset_span ⟨a.2, rfl⟩) (fun _ ↦ rfl) hJ (span_combine f g).ge hx hd
  let Y := pull Prod.snd (fun a : α × β ↦ f a.1) (k + 1) y
  have hY : Y ∈ terms (combine f g) 1 (k + 1) := by
    refine ⟨hy.1.pullback _ _, ?_⟩
    intro a
    unfold Y
    rw [span_combine, Nat.mul_one, mul_pow, pull_apply]
    apply Ideal.mul_mem_mul
    · simpa using (Ideal.prod_mem_prod (s := Finset.univ)
        (I := fun _ ↦ Ideal.span (Set.range f))
        (x := fun j ↦ f (a j).1) fun j _ ↦ Ideal.subset_span ⟨(a j).1, rfl⟩)
    · simpa only [Nat.mul_one] using hy.2 (Prod.snd ∘ a)
  have hy' : differential (combine f g) _ Y =
      w • pull (fun a : α × β ↦ p a.2) v _ x := by
    unfold Y
    rw [differential_pull _ _ g (combine f g) (fun a ↦ mul_comm _ _), he, map_smul]
    congr 1
    funext a
    simp only [pull_apply, v, Finset.prod_mul_distrib, mul_assoc, Function.comp_apply]
    rfl
  refine ⟨Y - w • z, Submodule.sub_mem _ hY (Submodule.smul_mem _ _ hz), ?_⟩
  rw [map_sub, map_smul, h, hy', smul_sub, sub_sub_cancel]
  simp [productPull]

/-- The refining list depends only on the initial refinement, not on the
cocycle. The degree is positive and the coefficient ring is arbitrary. -/
theorem product_level_one [Fintype α] [Fintype β] (w : R) (f : α → R) (h : β → R)
    {r N : ℕ} (hr : 1 ≤ r) (hm : r ≤ N) (hN : (r - 1) * Fintype.card (α × β) < N)
    (k : ℕ) (htest : ∀ x, w • refineClasses f h hr (k + 1) x = 0) :
    ∀ x, w • refineClasses f (diagonal (combine f h) r N) (le_refl 1) (k + 1) x = 0 := by
  apply (refinement_equations ..).mpr
  intro x hx hd
  simp only [pow_one] at hd ⊢
  obtain ⟨y, hy, he⟩ := level_one_equations w f h hr hm hN (k + 1) htest x hx hd
  exact full_product f _ (fun a ↦ a.1.1) (ratio f h r N) (diagonal_ratio f h hr)
    (ratio_ideal f h hr hm hN).ge w hx hd hy he

end ScottishThirtyNine
end
