module
public import LocalPerfectoid.Questions.Q39.RadiusIntrinsic

/-! # Transport across the common component cut out by an idempotent -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic.Component

open Change

variable {B α : Type} [CommRing B] {R T : Subring B} {k : ℕ} {u : B}
  {g : α → R} {g' : α → T}

/-- Equality after multiplication by a fixed scalar is preserved by
finite products, including the empty product. -/
private theorem prod_eq (hg : ∀ i, u * T.subtype (g' i) = u * R.subtype (g i))
    (a : Fin k → α) (s : Finset (Fin k)) :
    u * (∏ i ∈ s, T.subtype (g' (a i))) = u * (∏ i ∈ s, R.subtype (g (a i))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc, hg,
      mul_right_comm, ih, mul_right_comm, mul_assoc]

/-- Transport integral alternating arrays without changing the arity or
using a power of the scalar that depends on the arity. -/
theorem entries [Fintype α] (hu : ∀ a : R, u * R.subtype a ∈ T)
    (hg : ∀ i, u * T.subtype (g' i) = u * R.subtype (g i))
    {x : Cochains R α k} (hx : Entries g x) :
    ∃ y : Cochains T α k, Entries g' y ∧ ∀ t, T.subtype (y t) = u * R.subtype (x t) := by
  have hy : Layer T (T.subtype ∘ g') 1 (u • (R.subtype ∘ x)) := by
    refine ⟨((alt_coe x).mpr hx.1).smul _, fun t ↦ ?_⟩
    rw [Nat.mul_one, ← span_words']
    have ht : x t ∈ ideal (words g k) := by
      unfold ideal
      rw [span_words]
      exact hx.2 t
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine (Submodule.mem_span_range_iff_exists_fun T).mpr
      ⟨fun i ↦ (⟨_, hu (c i)⟩ : T), ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hc, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (u * R.subtype (c a)) * (∏ i, T.subtype (g' (a i))) =
      u * R.subtype (c a * ∏ i, g (a i))
    rw [map_mul, map_prod, mul_right_comm, prod_eq hg, mul_right_comm, mul_assoc]
  obtain ⟨y, hy, he⟩ := (layer_image g' _).mp hy
  exact ⟨y, (entries_iff _ _).mp hy, fun t ↦ congrFun he t⟩

theorem diff (hg : ∀ i, u * T.subtype (g' i) = u * R.subtype (g i))
    {x : Cochains R α k} {y : Cochains T α k}
    (hx : ∀ t, T.subtype (y t) = u * R.subtype (x t)) (t : Fin (k + 1) → α) :
    T.subtype (differential g' _ y t) = u * R.subtype (differential g _ x t) := by
  simp only [differential_apply, map_sum, map_mul, map_pow, map_neg, map_one, hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_comm _ u, mul_left_comm u, hg]
  ac_rfl

theorem agree_mem [Fintype α] (hg : ∀ i, u * T.subtype (g' i) = u * R.subtype (g i))
    (ht : ideal (R.subtype ∘ g) = ⊤) : u ∈ ideal (T.subtype ∘ g') := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp ht)
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i ↦ c i * u, ?_⟩
  simp only [Function.comp_apply, mul_assoc, hg]
  simp only [Function.comp_apply] at hc
  simpa only [Finset.mul_sum, mul_left_comm u, mul_one] using congrArg (u * ·) hc

theorem scalar_mem [Fintype α] (w : R) (hw : ∀ x : B, w.val * x ∈ R)
    (ht : ideal (R.subtype ∘ g) = ⊤) : w ∈ ideal g := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp ht)
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i ↦ ⟨_, hw (c i)⟩, R.subtype_injective ?_⟩
  rw [map_sum]
  simp only [Function.comp_apply, Subring.subtype_apply] at hc
  simp only [map_mul, Subring.subtype_apply, mul_assoc]
  rw [← Finset.mul_sum, hc, mul_one]

end ScottishThirtyNine.Charts.Intrinsic.Component
end
