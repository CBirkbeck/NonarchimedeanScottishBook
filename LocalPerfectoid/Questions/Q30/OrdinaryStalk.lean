module

public import LocalPerfectoid.Questions.Q30.Model
public import LocalPerfectoid.Questions.Q30.Extend

/-!
# The ordinary endpoint has a field stalk

Evaluation embeds the stalk into the outer Gauss field. Its image is
the union of the ordinary annuli with rational inner endpoint.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Radii TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Filter Topology

variable (k : Type) [Field k]

/-- Extending from the full ordinary annulus to a right annulus needs
only power boundedness of the cut monomial. -/
theorem ordinary_extension (q : ℚ) (hl : a < (q : ℝ)) (hr : (q : ℝ) < b)
    (C : Type) [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [NonarchimedeanRing C] [T2Space C] [CompleteSpace C] (f : R k a b →+* C)
    (hc : Continuous f) (hu : IsPowerBounded (f (term (-(q.num, (q.den : ℤ))) 1))) :
    ∃ h : R k q b →+* C, Continuous h ∧ h.comp (res hl.le hr.le le_rfl) = f := by
  let i : Exp := (q.num, q.den)
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  obtain ⟨L, U, hL, hU, hs⟩ := split_difference (k := k) hl.le hr.le
  have H : Patching.Cut (res (k := k) le_rfl hl.le hr.le) (res hl.le hr.le le_rfl)
      (ev hl.le le_rfl) (ev le_rfl hr.le) :=
    ⟨cut_comm _ _, fun _ _ h _ ↦ res_inj _ _ _ h, glue _ _, fun z ↦ ⟨L z, U z, hs z⟩⟩
  obtain ⟨hp, ht, _, hd⟩ := left_decay (k := k) hl q.num q.den q.den_pos he
  have hv : ‖ev hl.le le_rfl (res le_rfl hl.le hr.le (term i 1 : R k a b))‖ ≤ 1 := by
    rw [res_term, ev_term, norm_term _ one_ne_zero, W, max_self]
    simp [i, wt, he]
  have hi : (term (-i) 1 : R k a b) * term i 1 = 1 := by
    rw [term_mul, neg_add_cancel, one_mul, term_one]
  obtain ⟨K, hK, h⟩ := H.chart_bound (fun x ↦ (norm_cut hl.le hr.le x).le)
    (ev_le _ _) 1 le_rfl (fun z ↦ ⟨L z, U z, hs z, by simpa using hL z, by simpa using hU z⟩)
    _ _ hi hv (by
      intro x ε hε
      let T := res (k := k) le_rfl hl.le hr.le
      have hlim : Tendsto (fun n : ℕ ↦ wt a i ^ n * ‖T x‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ht).mul_const ‖T x‖
      obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
        (hlim.eventually (gt_mem_nhds ((norm_nonneg _).trans_lt hε)))).exists
      refine ⟨n, hn, ?_⟩
      rw [map_mul, map_pow, res_term]
      refine (hd _ n).trans (max_le ?_ hn'.le)
      rw [cut_comm]
      exact (ev_le ..).trans hε.le)
  exact Patching.extend_of_chart_bound _ (res_inj ..) (res_dense _ _ _) _ hK h _ hc hu

local instance endpointField : NontriviallyNormedField (R k b b) := field irrational_b
local instance ordinaryTate : IsTateRing (R k a b) := tate_ordinary _ _ _

variable {Ap : Subring (R k a b)}
  (hAp : ∀ ⦃z⦄, z ∈ Ap → IsPowerBounded z)

abbrev ordinaryBoundary := point hAp (ev a_le_b le_rfl : R k a b →+* R k b b) (ev_cont _ _)

def ordinaryEvaluator : Evaluator (ordinaryBoundary k hAp) (R k b b) where
  f := ev a_le_b le_rfl
  cont := ev_cont _ _
  unit x hx := isUnit_iff_ne_zero.mpr (point_ne hAp _ (ev_cont _ _) x hx)
  bounded := by
    intro t s hs h
    apply IsPowerBounded.of_norm_le_one
    have hle := (point_le hAp _ (ev_cont _ _) t s).mp h
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_
    rw [← norm_mul]
    rw [(show IsUnit (ev a_le_b le_rfl s) from isUnit_iff_ne_zero.mpr
      (point_ne hAp _ (ev_cont _ _) s hs)).mul_val_inv, norm_one]

variable (P : PairOfDefinition (R k a b))

theorem ordinary_factors (q : Cuts) :
    ∃ g : R k q.val b →+* Stalk P (ordinaryBoundary k hAp),
      Factors P hAp (ordinaryBoundary k hAp) (res q.property.1.le q.property.2.le le_rfl) g := by
  refine factor_of_bounded P hAp _ (term (-(q.val.num, (q.val.den : ℤ))) 1) ?_
    (ordinary_extension k q.val q.property.1 q.property.2)
  have he : (q.val : ℝ) * q.val.den = (q.val.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.val.den_pos.ne')]
  rw [← map_one (ordinaryBoundary k hAp).val.valuation, point_le, map_one, norm_one,
    ev_term, norm_term _ one_ne_zero, W, max_self]
  exact (right_decay (k := k) q.property.2 _ _ q.val.den_pos he).2.1.le

variable (hP : P.ringOfDefinition ≤ Ap)

include hP in
theorem ordinary_model :
    ∃ f : Stalk P (ordinaryBoundary k hAp) →+* R k b b, Function.Injective f ∧
      IsLocalHom f ∧ ∀ z, z ∈ f.range ↔
        ∃ q : Cuts, z ∈ (ev (k := k) q.property.2.le (le_rfl : b ≤ b)).range := by
  let v := ordinaryEvaluator k hAp
  obtain ⟨f, hf⟩ := v.exists_stalk P hAp
  choose g hg using ordinary_factors k hAp P
  have he (q : Cuts) : f.comp (g q) = ev q.property.2.le (le_rfl : b ≤ b) :=
    (hg q).eval (res_dense _ _ _) v f hf _ (ev_cont _ _)
      (RingHom.ext (ev_res q.property.1.le q.property.2.le le_rfl q.property.2.le le_rfl))
  have H (z : Stalk P (ordinaryBoundary k hAp)) : ∃ q, ∃ y, g q y = z := by
    obtain ⟨i, hi⟩ := factor_germ P hAp (x := ordinaryBoundary k hAp) z
    let t := i.val.pres
    obtain ⟨_, hn, hd⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp i.property)
    have hden : (ordinaryBoundary k hAp).val.valuation t.den ≠ 0 :=
      fun h ↦ hd ((valuation_le_iff _ _ _).mp (by rw [h, map_zero]))
    obtain ⟨q, hl, hr, hu, hb⟩ := outer_divide t.den t.num id
      (point_ne hAp _ (ev_cont _ _) _ hden)
      (fun x hx ↦ (point_le hAp _ (ev_cont _ _) _ _).mp
        ((valuation_le_iff _ _ _).mpr (hn x hx)))
    let j : Cuts := ⟨q, hl, hr⟩
    have hp (x) (hx : x ∈ t.num) :
        IsPowerBounded (res hl.le hr.le le_rfl x * ↑hu.unit⁻¹) := by
      obtain ⟨w, hw, hw'⟩ := hb x hx
      have hw₀ : res hl.le hr.le le_rfl x * ↑hu.unit⁻¹ = w := by
        apply hu.mul_right_inj.mp
        rw [mul_left_comm, hu.mul_val_inv, mul_one, hw]
        rfl
      rw [hw₀]
      exact IsPowerBounded.of_norm_le_one hw'
    obtain ⟨y, hy, _⟩ := hi _ (res hl.le hr.le le_rfl) (res_cont _ _ _) hu hp
    exact ⟨j, y, hy _ (hg j)⟩
  refine ⟨f, ?_, Evaluator.isLocalHom P hP hAp _ (ev_cont a_le_b le_rfl) v rfl f hf, ?_⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    obtain ⟨q, y, rfl⟩ := H z
    have h : ev q.property.2.le (le_rfl : b ≤ b) y = 0 := by rw [← he]; exact hz
    rw [(ev_inj _ _) (h.trans (map_zero _).symm), map_zero]
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨q, y, rfl⟩ := H x
      exact ⟨q, y, DFunLike.congr_fun (he q).symm y⟩
    · rintro ⟨q, y, rfl⟩
      exact ⟨g q y, DFunLike.congr_fun (he q) y⟩

include hP in
theorem ordinary_stalk_field : IsField (Stalk P (ordinaryBoundary k hAp)) := by
  obtain ⟨f, hi, hu, _⟩ := ordinary_model k hAp P hP
  refine ⟨⟨0, 1, fun h ↦ (zero_ne_one : (0 : R k b b) ≠ 1)
    (by simpa only [map_zero, map_one] using congrArg f h)⟩,
    mul_comm, fun {z} hz ↦ ?_⟩
  exact (isUnit_of_map_unit f z (isUnit_iff_ne_zero.mpr
    (fun h ↦ hz (hi (h.trans (map_zero _).symm))))).exists_right_inv

end ScottishThirty.Annulus
