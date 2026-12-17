module

public import LocalPerfectoid.Questions.Q39.PlusCriterion

/-! # Changing the bounded model in the simultaneous equation test

A single ambient unit clears all coefficients of a bounded model into
an open one. Applied to a word of length k and its coefficient, the
clearing scalar occurs k+1 times. The corresponding factors in a cycle
and its primitive cancel except for two fixed units. In particular the
same auxiliary list still works for every cycle and every degree.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Change

open TauCeti TauCeti.Huber Topology
open scoped Pointwise

variable {B : Type} [CommRing B] {R T : Subring B}
  {α : Type} {k : ℕ} {u : B}

section Algebra

variable {g : α → R} {g' : α → T}

private theorem scale_top [Fintype α] (hu : IsUnit u)
    (hg : ∀ i, T.subtype (g' i) = u * R.subtype (g i))
    (ht : ideal (R.subtype ∘ g) = ⊤) :
    ideal (T.subtype ∘ g') = ⊤ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp ht)
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, ?_⟩) hu
  simp only [Function.comp_apply, hg]
  simp only [Function.comp_apply] at hc
  simpa only [Finset.mul_sum, mul_left_comm u, mul_one] using congrArg (u * ·) hc

/-- Scale all entries of an array by one factor per letter of a word
and one more for its coefficient. -/
private theorem scale_entries [Fintype α] (hu : ∀ a : R, u * R.subtype a ∈ T)
    (hg : ∀ i, T.subtype (g' i) = u * R.subtype (g i))
    {x : Cochains R α k} (hx : Entries g x) :
    ∃ x' : Cochains T α k, Entries g' x' ∧
      ∀ t, T.subtype (x' t) = u ^ (k + 1) * R.subtype (x t) := by
  have hy : Layer T (T.subtype ∘ g') 1 (u ^ (k + 1) • (R.subtype ∘ x)) := by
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
      u ^ (k + 1) * R.subtype (c a * ∏ i, g (a i))
    simp only [hg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, map_mul, map_prod, pow_succ]
    ac_rfl
  obtain ⟨y, hy, he⟩ := (layer_image g' _).mp hy
  exact ⟨y, (entries_iff _ _).mp hy, fun t ↦ congrFun he t⟩

private theorem scale_diff (hg : ∀ i, T.subtype (g' i) = u * R.subtype (g i))
    {x : Cochains R α k} {x' : Cochains T α k}
    (hx : ∀ t, T.subtype (x' t) = u ^ (k + 1) * R.subtype (x t)) (t : Fin (k + 1) → α) :
    T.subtype (differential g' _ x' t) =
      u * u ^ (k + 1) * R.subtype (differential g _ x t) := by
  simp only [differential_apply, map_sum, map_mul, map_pow, map_neg, map_one, hg, hx,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl

end Algebra

/-- A purely algebraic transport lemma. The clearing elements are required
to be units only in the ambient ring. -/
theorem unitEquations_transfer {u : T} {v : R}
    (hu : IsUnit (u : B)) (hv : IsUnit (v : B))
    (hut : ∀ x : T, u.val * T.subtype x ∈ R) (hvr : ∀ x : R, v.val * R.subtype x ∈ T)
    {j : ℕ} (ht : UnitEquations R j) : UnitEquations T j := by
  obtain ⟨w, hw, H⟩ := ht
  refine ⟨⟨u.val * (v.val * R.subtype w), T.mul_mem u.property (hvr w)⟩, hu.mul (hv.mul hw), ?_⟩
  intro ι _ _ g hg
  let g' (i : ι) : R := ⟨_, hut (g i)⟩
  have eg (i : ι) : R.subtype (g' i) = u.val * T.subtype (g i) := rfl
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := H g' (scale_top hu eg hg)
  let h' (i : κ) : T := ⟨u.val * (v.val * R.subtype (h i)), T.mul_mem u.property (hvr _)⟩
  have eh (i : κ) : T.subtype (h' i) = u.val * v.val * R.subtype (h i) :=
    (mul_assoc _ _ _).symm
  have ehg (i : ι × κ) :
      T.subtype (combine g h' i) = v.val * R.subtype (combine g' h i) := by
    simp only [combine, map_mul, eh, eg]
    ac_rfl
  refine ⟨κ, hκ, hne, h', scale_top (hu.mul hv) eh hh, ?_⟩
  intro i x hx hdx
  obtain ⟨x', hx', ex⟩ := scale_entries hut eg hx
  have hdx' : differential g' _ x' = 0 := by
    funext t
    apply R.subtype_injective
    rw [scale_diff eg ex, hdx, Pi.zero_apply, Pi.zero_apply, map_zero, mul_zero, map_zero]
  obtain ⟨y, hy, ey⟩ := he i x' hx' hdx'
  obtain ⟨y', hy', ey'⟩ := scale_entries hvr ehg hy
  refine ⟨y', hy', fun t ↦ T.subtype_injective ?_⟩
  rw [scale_diff ehg ey', ey]
  simp only [map_mul, map_prod, ex, eh, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,
    Fintype.card_fin]
  change v.val * v.val ^ (i.val + 1 + 1) * _ =
    u.val * (v.val * R.subtype w) * _
  rw [pow_succ u.val (i.val + 2)]
  ac_rfl

variable [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

private theorem clearing_element (ho : IsOpen (R : Set B))
    (hb : Huber.IsBounded (R : Set B)) (ht : IsOpen (T : Set B)) :
    ∃ v : R, IsUnit (v : B) ∧ ∀ x : R, v.val * R.subtype x ∈ T := by
  obtain ⟨p, hp⟩ := exists_pseudo ho
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hp.isTopologicallyNilpotent (ht.mem_nhds T.zero_mem)
  refine ⟨p ^ n, by rw [Subring.coe_pow]; exact hp.isUnit.pow _, fun x ↦ ?_⟩
  rw [Subring.coe_pow]
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) x.property)

/-- The simultaneous denominator-one test is independent of the chosen
open bounded subring. Coherence of either model is unnecessary. -/
theorem change_unitEquations (ho : IsOpen (R : Set B)) (hR : Huber.IsBounded (R : Set B))
    (ho' : IsOpen (T : Set B)) (hT : Huber.IsBounded (T : Set B)) (j : ℕ) :
    UnitEquations R j ↔ UnitEquations T j := by
  obtain ⟨v, hv, hvr⟩ := clearing_element ho hR ho'
  obtain ⟨u, hu, hut⟩ := clearing_element ho' hT ho
  exact ⟨unitEquations_transfer hu hv hut hvr, unitEquations_transfer hv hu hvr hut⟩

end ScottishThirtyNine.Charts.Change
end
