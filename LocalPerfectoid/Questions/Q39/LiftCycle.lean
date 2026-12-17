module

public import LocalPerfectoid.Questions.Q39.RadiusIntrinsic

/-! # Lifting alternating numerator cycles through a quotient

Lift entries by ordering their labels. If the kernel is infinitely divisible
by a regular element of the list ideal which stays regular downstairs, then
insertion gives a primitive in the kernel for every error of closedness.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Reduction

variable {R S α : Type} [CommRing R] [CommRing S] {k : ℕ}

private theorem zero_of_sorted [LinearOrder α] {x : Cochains R α (k + 1)}
    (hx : Alternates x) (hz : ∀ t, StrictMono t → x t = 0)
    (t : Fin (k + 1) → α) : x t = 0 := by
  by_cases ht : StrictMono t
  · exact hz _ ht
  rw [Fin.strictMono_iff_lt_succ] at ht
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  have ha := (adj_iff x).mp hx _ _ (Ordered.swap_adj t i)
  rcases hi.eq_or_lt with h | h
  · apply ha.1
    funext j
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with hj hj
    · rw [hj, h]
    · rw [hj, h]
    · rfl
  rw [ha.2, zero_of_sorted hx hz (t ∘ Equiv.swap i.castSucc i.succ), neg_zero]
termination_by (Finset.univ.inversions t).card
decreasing_by
  exact Finset.card_inversions_comp_swap_lt
    (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Fin.castSucc_lt_succ, h⟩)

variable [Fintype α] (φ : R →+* S) (hs : Function.Surjective φ)

include hs in
/-- Lift every numerator array without inverting any factorials. The
extension by signs includes a separate zero condition on repeated labels. -/
theorem lift_entries (g : α → R) (x : Cochains S α k) (hx : Entries (φ ∘ g) x) :
    ∃ y : Cochains R α k, Entries g y ∧ φ ∘ y = x := by
  classical
  let : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have hm (t) : ∃ y ∈ ideal g ^ k, φ y = x t := by
    rw [← Ideal.mem_map_iff_of_surjective φ hs, Ideal.map_pow, ideal, Ideal.map_span,
      ← Set.range_comp]
    exact hx.2 t
  choose y hy he using hm
  refine ⟨Ordered.extend y, ⟨Ordered.extend_alternates y, ?_⟩, ?_⟩
  · intro t
    rw [Ordered.extend]
    split
    · rw [zsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hy _)
    · exact Submodule.zero_mem _
  · have h (t : Fin k → α) (ht : StrictMono t) :
        (φ ∘ Ordered.extend y - x) t = 0 := by
      rw [Pi.sub_apply, Function.comp_apply, Ordered.extend_apply y ht, he, sub_self]
    apply sub_eq_zero.mp
    funext t
    cases k with
    | zero => exact h t (fun a ↦ Fin.elim0 a)
    | succ k =>
      exact zero_of_sorted (α := α)
        ((Change.map_alternates φ (Ordered.extend_alternates y)).sub hx.1) h t

variable {d : R} (hr : IsLeftRegular d) (hr' : IsLeftRegular (φ d))
    (hv : ∀ a : R, φ a = 0 → ∀ n : ℕ, d ^ n ∣ a)
    (g : α → R) (hd : d ∈ ideal g)

include hr hr' hv hd in
/-- Every alternating closed array in the kernel is the differential of
an integral array in the kernel. The original array need not be assumed
to satisfy the ideal membership conditions. -/
theorem kernel_primitive (x : Cochains R α (k + 1)) (hx : Alternates x)
    (hc : differential g _ x = 0) (hφ : φ ∘ x = 0) :
    ∃ y : Cochains R α k, Entries g y ∧ differential g _ y = x ∧ φ ∘ y = 0 := by
  choose z hz using fun t ↦ hv (x t) (congrFun hφ t) 1
  simp only [pow_one] at hz
  have he : x = d • z := funext hz
  have hk (t) : φ (z t) = 0 := by
    apply hr'
    change φ d * φ (z t) = φ d * 0
    rw [← map_mul, ← hz, mul_zero]
    exact congrFun hφ t
  have ha : Alternates z := by
    refine (adj_iff _).mpr fun t u h ↦ ?_
    obtain ⟨h0, h1⟩ := (adj_iff _).mp hx _ _ h
    exact ⟨fun hu ↦ hr (by dsimp only; rw [← hz, h0 hu, mul_zero]),
      hr (by dsimp only; rw [mul_neg, ← hz, ← hz, h1])⟩
  have hc' : differential g _ z = 0 := by
    rw [he, map_smul] at hc
    funext t
    exact hr ((congrFun hc t).trans (mul_zero d).symm)
  have hc'' (i : α) : differential g _ (insertFirst i z) = g i • z := by
    have h := contraction g i z
    rw [hc'] at h
    exact (sub_eq_zero.mp (show g i • z - differential g _ (insertFirst i z) = 0 from h.symm)).symm
  obtain ⟨c, hd'⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
  refine ⟨∑ i, c i • insertFirst i z, ?_, ?_, ?_⟩
  · rw [← entries_iff]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    refine (entries_iff _ _).mpr ⟨ha.insert i, fun t ↦ ?_⟩
    obtain ⟨a, ha'⟩ := hv _ (hk (Fin.cons i t)) k
    rw [insertFirst, ha']
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hd k)
  · simp only [map_sum, map_smul, hc'', smul_smul, ← Finset.sum_smul, hd', he]
  · funext t
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      insertFirst, map_sum, map_mul, hk, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

include hs hr hr' hv hd in
/-- Specialization is surjective on denominator-one cycles in every
nonnegative cohomological degree. -/
theorem lift_cycle (x : Cochains S α (k + 1)) (hx : Entries (φ ∘ g) x)
    (hc : differential (φ ∘ g) _ x = 0) :
    ∃ y : Cochains R α (k + 1), Entries g y ∧ differential g _ y = 0 ∧ φ ∘ y = x := by
  obtain ⟨y, hy, he⟩ := lift_entries φ hs g x hx
  have hφ : φ ∘ differential g _ y = 0 := by
    have h := Change.map_differential φ g 1 y
    simpa only [pow_one, he, hc] using h
  obtain ⟨z, hz, hc', hk⟩ := kernel_primitive φ hr hr' hv g hd _ (hy.1.diff g)
    (differential_squared g y) hφ
  refine ⟨y - z, ⟨hy.1.sub hz.1, fun t ↦ (ideal g ^ (k + 1)).sub_mem (hy.2 t) (hz.2 t)⟩, ?_, ?_⟩
  · rw [map_sub, hc', sub_self]
  · funext t
    rw [Function.comp_apply, Pi.sub_apply, map_sub, show φ (z t) = 0 from congrFun hk t, sub_zero]
    exact congrFun he t

end ScottishThirtyNine.Charts.Reduction
end
