module

public import LocalPerfectoid.Questions.Q39.Shift

/-! # Simultaneous control of integral multipliers in numerator arrays

A single auxiliary list can absorb any finite family of integral
coefficients, by taking generators for their finite algebra and clearing
denominators. This also works for affinoids with nilpotents.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Change
open TauCeti TauCeti.Huber Filter Topology
open scoped Pointwise

variable {B α β γ δ : Type} [CommRing B] {R S : Subring B} {k m r : ℕ}

theorem span_product (R : Subring B) (f : α → B) (h : β → B) :
    span R (combine f h) = span R f * span R h := by
  unfold span
  rw [Submodule.span_mul_span]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨i, a⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨(i, a), rfl⟩

theorem unit_product {f : α → B} {h : β → B} (hf : ideal f = ⊤) (hh : ideal h = ⊤) :
    ideal (combine f h) = ⊤ := by
  unfold ideal at *
  rw [span_combine, hf, hh, Ideal.top_mul]

theorem stable_power {M : Submodule R B} {c : B}
    (hc : ∀ z ∈ M, c * z ∈ M) (hn : 0 < k) {x : B} (hx : x ∈ M ^ k) :
    c * x ∈ M ^ k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ'] at hx ⊢
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb; rw [← mul_assoc]; exact Submodule.mul_mem_mul (hc a ha) hb
  intro a b ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb

theorem ratio_mem (R : Subring B) (h : β → B) (t : Fin k → β) (m : ℕ) :
    (∏ i, h (t i) ^ m) ∈ (span R h) ^ (k * m) := by
  rw [Finset.prod_pow, pow_mul]
  apply Submodule.pow_mem_pow
  rw [← span_words']
  exact Submodule.subset_span (Set.mem_range_self t)

theorem shifted {f : α → B} {h : β → B} {u : B} (t : Fin k → β)
    {x : B} [Fintype α] (c : (Fin (k * m) → α) → S)
    (hx : ∑ i, c i • words f (k * m) i = x)
    (hs : ∀ i z, z ∈ span R h → (u * (c i : B)) * z ∈ span R h)
    (hn : 0 < k * m) :
    u * ((∏ i, h (t i) ^ m) * x) ∈ span R (combine f h) ^ (k * m) := by
  rw [span_product, mul_pow, ← hx, Finset.mul_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro a _
  rw [Subring.smul_def, smul_eq_mul]
  have ha : words f (k * m) a ∈ span R f ^ (k * m) := by
    rw [← span_words']
    exact Submodule.subset_span (Set.mem_range_self a)
  convert Submodule.mul_mem_mul ha (stable_power (hs a) hn (ratio_mem R h t m)) using 1
  ac_rfl

variable [TopologicalSpace B] [IsTopologicalRing B] {p : B}

/-- One multiplier list, with unit span in the ambient ring, makes all
the given products lie in the chosen subring. Its span there is stable
under each member of a specified finite family of integral elements. -/
theorem stable_list (ho : IsOpen (R : Set B)) (hp : IsPseudoUniformizer p)
    [Fintype γ] [Fintype δ] (c : γ → B) (hc : ∀ i, IsIntegral R (c i)) (v : δ → B) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (h : β → B),
      ideal h = ⊤ ∧ (∀ a, combine v h a ∈ R) ∧ ∀ i z, z ∈ span R h → c i * z ∈ span R h := by
  let M := Algebra.adjoin R (Set.range c)
  have hfg : M.toSubmodule.FG := fg_adjoin_of_finite (Set.finite_range c)
    (by rintro _ ⟨i, rfl⟩; exact hc i)
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let t : Option (Fin n) → B := fun a ↦ a.elim 1 s
  have ht (a) : t a ∈ M := by
    cases a with
    | none => exact M.one_mem
    | some i =>
      change s i ∈ M.toSubmodule
      rw [← hs]; exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨N, hN⟩ := clear ho hp (combine v t)
  let h : Option (Fin n) → B := fun i ↦ p ^ N * t i
  have hspan (x : B) (hx : x ∈ M) : p ^ N * x ∈ span R h := by
    change x ∈ M.toSubmodule at hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span (Set.mem_range_self (some i))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ ix iy => rw [mul_add]; exact Submodule.add_mem _ ix iy
    | smul r x _ ix => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ix
  refine ⟨_, inferInstance, inferInstance, h, Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span (Set.mem_range_self none)) ?_, ?_, ?_⟩
  · change IsUnit (p ^ N * 1)
    rw [mul_one]; exact hp.isUnit.pow _
  · intro a
    change v a.1 * (p ^ N * t a.2) ∈ R
    rw [mul_left_comm]
    exact hN a
  intro i z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    change c i * (p ^ N * t j) ∈ span R h
    rw [mul_left_comm]
    exact hspan _ (M.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (ht j))
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ ix iy => rw [mul_add]; exact Submodule.add_mem _ ix iy
  | smul r x _ ix => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ix

/-- After one common product refinement the scaled numerator array can
be read with coefficients in the other open subring. -/
theorem change_layer (ho : IsOpen (R : Set B)) (hp : IsPseudoUniformizer p)
    {u : B} (hu : ∀ s : S, IsIntegral R (u * s.val))
    [Fintype α] [Fintype δ] (v : δ → B)
    {f : α → B} {x : Cochains B α k} (hx : Layer S f m x) (hn : 0 < k * m) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (h : β → B),
      ideal h = ⊤ ∧ (∀ a, combine v h a ∈ R) ∧
      Layer R (combine f h) m (u • productPull f h m m k x) := by
  classical
  have hc (t : Fin k → α) := (Submodule.mem_span_range_iff_exists_fun S).mp
    ((span_words' S f (k * m)).symm ▸ hx.2 t : x t ∈ span S (words f (k * m)))
  choose c he using hc
  obtain ⟨β, hb, hne, h, hh, hv, hs⟩ := stable_list ho hp
    (fun i : (Fin k → α) × (Fin (k * m) → α) ↦ u * (c i.1 i.2).val) (fun _ ↦ hu _) v
  refine ⟨β, hb, hne, h, hh, hv, (hx.1.pullback _ _).smul u, fun t ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, productPull, pull_apply, Nat.sub_self, pow_zero, one_mul]
  exact shifted (Prod.snd ∘ t) (c (Prod.fst ∘ t)) (he _) (fun i ↦ hs (_, i)) hn

end ScottishThirtyNine.Charts.Change
end
