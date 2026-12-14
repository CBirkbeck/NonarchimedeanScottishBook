module

public import LocalPerfectoid.Questions.Q35.ConcreteObstructionSlopes
public import LocalPerfectoid.Questions.Q35.GluedDiscGauss
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Slopes on paths in the closed unit disc

At radius zero the path through a is evaluation at a. At larger radii it
is the Gauss norm centered at a. Factoring a polynomial into linear factors
makes each one-sided order a count of roots with their multiplicities.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction.Paths
open Polynomial Filter Topology Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def path (a : K) (r : ℝ) : DiscSpace K :=
  if ha : ‖a‖ ≤ 1 then
    if hr : 0 < r ∧ r ≤ 1 then
      ⟨(exists_discGauss a ha r hr.1 hr.2).choose,
        (exists_discGauss a ha r hr.1 hr.2).choose_spec.1⟩
    else classical a ha
  else classical 0 (by simp)

theorem path_zero (a : K) (ha : ‖a‖ ≤ 1) : path a 0 = classical a ha := by
  simp [path, ha]

theorem path_linear (a : K) (ha : ‖a‖ ≤ 1) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (b : K) :
    (path a r).val (X - C b) = max r (dist a b) := by
  rcases hr.1.eq_or_lt with h|h
  · subst r
    rw [path_zero _ ha, max_eq_right dist_nonneg, dist_eq_norm]
    change ‖(X - C b).eval a‖ = _
    rw [eval_sub, eval_X, eval_C]
  · rw [path, dite_eq_left ha, dite_eq_left (And.intro h hr.2), dist_eq_norm]
    exact (exists_discGauss a ha r h hr.2).choose_spec.2.1 b

def weight (m : Multiset K) (a : K) (r : ℝ) : ℝ :=
  (m.map (fun b => max r (dist a b))).prod

omit [IsUltrametricDist K] in
@[simp] theorem weight_cons (x : K) (m : Multiset K) (a : K) (r : ℝ) :
    weight (x ::ₘ m) a r = max r (dist a x) * weight m a r := by
  simp [weight]

variable [IsAlgClosed K]

theorem path_polynomial (a : K) (ha : ‖a‖ ≤ 1) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (p : K[X]) :
    (path a r).val p = ‖p.leadingCoeff‖ * weight p.roots a r := by
  have hv := (path a r).property
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [hv.mul, hv.c]
  congr 1
  induction p.roots using Multiset.induction_on with
  | empty => simp [weight, hv.one]
  | cons b l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, hv.mul, path_linear a ha r hr b, ih, weight_cons]

theorem path_eq (a b : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (r : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) (hab : dist a b ≤ r) : path a r = path b r := by
  have he (x : K) : max r (dist a x) = max r (dist b x) := by
    apply le_antisymm
    · exact max_le (le_max_left _ _) ((IsUltrametricDist.dist_triangle_max a b x).trans
        (max_le_max hab le_rfl))
    · exact max_le (le_max_left _ _) ((IsUltrametricDist.dist_triangle_max b a x).trans
        (max_le_max (by rw [dist_comm]; exact hab) le_rfl))
  apply Subtype.ext
  funext p
  rw [path_polynomial a ha r hr, path_polynomial b hb r hr]
  simp only [weight, he]

theorem path_continuous (a : K) (ha : ‖a‖ ≤ 1) :
    ContinuousOn (path a) (Icc (0:ℝ) 1) := by
  apply (Topology.IsInducing.subtypeVal (t := {v : K[X] → ℝ | DiscVal v})).continuousOn_iff.mpr
  apply continuousOn_pi.mpr
  intro p
  have hw (m : Multiset K) : Continuous (weight m a) := by
    induction m using Multiset.induction_on with
    | empty =>
      change Continuous (fun r => weight (0 : Multiset K) a r)
      simpa [weight] using (continuous_const (X := ℝ) (y := (1 : ℝ)))
    | cons x l ih =>
      change Continuous (fun r => weight (x ::ₘ l) a r)
      simp only [weight_cons]
      exact (continuous_id.max continuous_const).mul ih
  exact (continuous_const.mul (hw p.roots)).continuousOn.congr
    (fun r hr => path_polynomial a ha r hr p)

section Weight
omit [IsUltrametricDist K] [IsAlgClosed K]

theorem weight_flat (m : Multiset K) (a : K) (h : weight m a 0 ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), weight m a s = weight m a 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [weight]
  | cons b l ih =>
    rw [weight_cons, max_eq_right dist_nonneg] at h
    have h' := (mul_ne_zero_iff.mp h)
    filter_upwards [ih h'.2, Icc_mem_nhdsGT (lt_of_le_of_ne dist_nonneg h'.1.symm)]
      with s hs ht
    rw [weight_cons, weight_cons, hs, max_eq_right ht.2, max_eq_right dist_nonneg]

theorem weight_out (m : Multiset K) (a : K) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] r, weight m a s = weight m a r * (s/r) ^ cnt m a r := by
  induction m using Multiset.induction_on with
  | empty => simp [weight, cnt]
  | cons b l ih =>
    by_cases h : dist a b ≤ r
    · filter_upwards [ih, self_mem_nhdsWithin] with s hs ht
      have h' : r < s := ht
      rw [weight_cons, weight_cons, max_eq_left (h.trans h'.le), max_eq_left h, hs]
      simp only [cnt, Multiset.countP_cons, ite_eq_left h, pow_succ]
      rw [show s * (weight l a r * (s / r) ^ _ ) =
        (s/r * r) * (weight l a r * (s / r) ^ cnt l a r) from by
          rw [div_mul_cancel₀ _ hr.ne']; rfl]
      unfold cnt
      ring
    · filter_upwards [ih, Icc_mem_nhdsGT (lt_of_not_ge h)] with s hs ht
      rw [weight_cons, weight_cons, max_eq_right ht.2, max_eq_right (lt_of_not_ge h).le, hs]
      simp only [cnt, Multiset.countP_cons, ite_eq_right h, add_zero, mul_assoc]

theorem weight_in (m : Multiset K) (a : K) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[<] r, weight m a s = weight m a r * (s/r) ^ inside m a r := by
  induction m using Multiset.induction_on with
  | empty => simp [weight, inside]
  | cons b l ih =>
    by_cases h : dist a b < r
    · filter_upwards [ih, Icc_mem_nhdsLT h] with s hs ht
      rw [weight_cons, weight_cons, max_eq_left ht.1, max_eq_left h.le, hs]
      simp only [inside, Multiset.countP_cons, ite_eq_left h, pow_succ]
      rw [show s * (weight l a r * (s / r) ^ _ ) =
        (s/r * r) * (weight l a r * (s / r) ^ inside l a r) from by
          rw [div_mul_cancel₀ _ hr.ne']; rfl]
      unfold inside
      ring
    · filter_upwards [ih, self_mem_nhdsWithin] with s hs ht
      have h' : s < r := ht
      rw [weight_cons, weight_cons, max_eq_right (h'.le.trans (le_of_not_gt h)),
        max_eq_right (le_of_not_gt h), hs]
      simp only [inside, Multiset.countP_cons, ite_eq_right h, add_zero, mul_assoc]

end Weight


theorem path_flat (a : K) (ha : ‖a‖ ≤ 1) (p : K[X]) (hp : (path a 0).val p ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (path a s).val p = (path a 0).val p := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [path_polynomial a ha _ h0 p] at hp
  filter_upwards [weight_flat _ _ (mul_ne_zero_iff.mp hp).2, Icc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)]
    with s hs ht
  rw [path_polynomial a ha s ht, path_polynomial a ha _ h0 p, hs]

theorem path_law (a : K) (ha : ‖a‖ ≤ 1) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (U : Filter ℝ) (hU : Icc (0:ℝ) 1 ∈ U) (p : K[X]) (m : ℕ)
    (hw : ∀ᶠ s in U, weight p.roots a s = weight p.roots a r * (s/r)^m) :
    ∀ᶠ s in U, (path a s).val p = (path a r).val p * (s/r)^m := by
  filter_upwards [hU,hw] with s hs h
  rw [path_polynomial a ha s hs, path_polynomial a ha r hr, h, mul_assoc]

variable {ε : ℝ} {h : DiscSpace K → ℝ}

omit [IsAlgClosed K] in
theorem unclip (hh : Profile ε h) (v : DiscSpace K) (hv : ε < h v) (p q : K[X])
    (hle : ∀ᶠ u in 𝓝 v, h u = max ε (u.val p / u.val q)) :
    ∀ᶠ u in 𝓝 v, h u = u.val p / u.val q := by
  filter_upwards [hle, hh.cont.continuousAt.eventually (lt_mem_nhds hv)] with u hu ht
  have h' : ε < h u := ht
  exact (max_eq_right_of_lt ((lt_max_iff.mp (h'.trans_eq hu)).resolve_left (lt_irrefl _))) ▸ hu

theorem ratio_law (a : K) (ha : ‖a‖ ≤ 1) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (J : Set ℝ) (hJ : Icc (0:ℝ) 1 ∈ 𝓝[J] r) (hpos : ∀ᶠ s in 𝓝[J] r, 0 < s/r)
    (p q : K[X]) (m n : ℕ)
    (hp : ∀ᶠ s in 𝓝[J] r, weight p.roots a s = weight p.roots a r * (s/r)^m)
    (hq : ∀ᶠ s in 𝓝[J] r, weight q.roots a s = weight q.roots a r * (s/r)^n)
    (hl : ∀ᶠ u in 𝓝 (path a r), h u = u.val p / u.val q) :
    ∀ᶠ s in 𝓝[J] r, h (path a s) * (s/r)^n = h (path a r) * (s/r)^m := by
  have hc := ((path_continuous a ha).continuousWithinAt hr).mono_of_mem_nhdsWithin hJ
  filter_upwards [hc.eventually hl, path_law a ha r hr _ hJ p m hp,
    path_law a ha r hr _ hJ q n hq, hpos] with s hs hps hqs hspos
  rw [hs, hps, hqs, hl.self_of_nhds, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_pos hspos n).ne',
    div_mul_eq_mul_div]


theorem has_slopes (he : 0 < ε) (h : DiscSpace K → ℝ) (hh : Profile ε h) :
    ∃ g : K → ℝ → ℝ, ∃ F : Finset K, Slopes ε g F ∧
      ∀ a : K, ∀ ha : ‖a‖ ≤ 1, g a 0 = h (classical a ha) := by
  obtain ⟨F,hF⟩ := hh.law
  refine ⟨fun a r => h (path a r), F, ?_, fun a ha => congrArg h (path_zero a ha)⟩
  refine ⟨fun a ha => hh.cont.comp_continuousOn (path_continuous a ha),
    fun _ _ _ _ => hh.upper _, fun _ _ _ _ => hh.lower _,
    fun a b ha hb r hr hab => congrArg h (path_eq a b ha hb r hr hab), ?_, ?_⟩
  · intro a ha hv
    obtain ⟨p,q,hq,_,hl⟩ := hF (path a 0)
    have hval := unclip hh _ hv p q hl
    have hp : (path a 0).val p ≠ 0 := by
      intro hz
      have hpos := he.trans hv
      rw [hval.self_of_nhds, hz, zero_div] at hpos
      exact (lt_irrefl _ hpos)
    have hc : ContinuousWithinAt (path a) (Ioi 0) 0 :=
      ((path_continuous a ha).continuousWithinAt ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT zero_lt_one)
    filter_upwards [hc.eventually hval, path_flat _ ha _ hp, path_flat _ ha _ hq.ne']
      with s hs hps hqs
    rw [hs, hps, hqs, hval.self_of_nhds]
  · intro a ha r hr hr' hv
    obtain ⟨p,q,_,hroots,hl⟩ := hF (path a r)
    have hval := unclip hh _ hv p q hl
    have hr0 : r ∈ Icc (0:ℝ) 1 := ⟨hr.le,hr'.le⟩
    have hJ (J : Set ℝ) : Icc (0:ℝ) 1 ∈ 𝓝[J] r := nhdsWithin_le_nhds (Icc_mem_nhds hr hr')
    have hpos (J : Set ℝ) : ∀ᶠ s in 𝓝[J] r, 0 < s / r := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr)] with s hs
      exact div_pos hs hr
    refine ⟨p.roots, q.roots, hroots, ?_, ?_⟩
    · exact ratio_law _ ha _ hr0 _ (hJ _) (hpos _) p q _ _
        (weight_out _ _ _ hr) (weight_out _ _ _ hr) hval
    · intro b hb hab
      rw [path_eq a b ha hb r hr0 hab] at hval ⊢
      exact ratio_law _ hb _ hr0 _ (hJ _) (hpos _) p q _ _
        (weight_in _ _ _ hr) (weight_in _ _ _ hr) hval

end LocalPerfectoid.ScottishBook.Obstruction.Paths
