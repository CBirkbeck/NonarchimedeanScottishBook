module

public import LocalPerfectoid.Questions.Q30.Cut
public import LocalPerfectoid.Questions.Q30.Principal

/-!
# The unit locus of an ordinary Laurent series

A single polynomial approximates a nonzero series with strictly smaller
error at every radius of a compact interval. Failure of invertibility at
a singleton requires a tie between two dominant terms of this polynomial.
Even at a rational point, an inverse at a singleton extends to some
neighbourhood by approximating the inverse and using a geometric series.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus

open UniformSpace IsUltrametricDist

variable {k : Type} [Field k] {l r s : ℝ}

/-- A strict norm bound at one radius persists on all sufficiently
small closed intervals around it. Both original endpoints are allowed. -/
theorem norm_lt_near (hl : l ≤ s) (hr : s ≤ r) (x : R k l r) {C : ℝ}
    (h : ‖ev hl hr x‖ < C) :
    ∃ d e : ℝ, s ∈ Set.Ioo d e ∧
      ∀ {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r),
        Set.Icc u v ⊆ Set.Ioo d e → ‖res hu huv hv x‖ < C := by
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x ((norm_nonneg _).trans_lt h)
  change dist x (↑y : R k l r) < C at hy
  rw [dist_eq_norm] at hy
  have hmem : ‖evalPoly s y‖ < C := by
    rw [← Completion.norm_coe, ← ev_coe hl hr]
    have he := (ev_le hl hr _).trans_lt hy
    rw [map_sub, norm_sub_rev] at he
    have hh := (norm_add_le_max _ _).trans_lt (max_lt he h)
    rwa [sub_add_cancel] at hh
  have ho : IsOpen {t | ‖evalPoly t y‖ < C} :=
    isOpen_lt (continuous_poly_radius y) continuous_const
  obtain ⟨d, e, hde, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hmem)
  refine ⟨d, e, hde, ?_⟩
  intro u v hu huv hv huv'
  have hsmall (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ‖ev (hu.trans ht.1) (ht.2.trans hv) x‖ < C := by
    have hab : ‖evalPoly t y‖ < C := hsub (huv' ht)
    rw [← Completion.norm_coe, ← ev_coe (hu.trans ht.1) (ht.2.trans hv)] at hab
    have he := (ev_le (hu.trans ht.1) (ht.2.trans hv) _).trans_lt hy
    rw [map_sub] at he
    have hh := (norm_add_le_max _ _).trans_lt (max_lt he hab)
    rwa [sub_add_cancel] at hh
  rw [endpoints huv, ev_res, ev_res]
  exact max_lt (hsmall u ⟨le_rfl, huv⟩) (hsmall v ⟨huv, le_rfl⟩)

/-- Invertibility at a Gauss point spreads to a whole interval, with no
irrationality or distinct leading term hypothesis. -/
theorem unit_near (hl : l ≤ s) (hr : s ≤ r) (x : R k l r) (hx : IsUnit (ev hl hr x)) :
    ∃ d e : ℝ, s ∈ Set.Ioo d e ∧
      ∀ {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r),
        Set.Icc u v ⊆ Set.Ioo d e → IsUnit (res hu huv hv x) := by
  obtain ⟨y, hy⟩ := hx.exists_left_inv
  have hd : DenseRange (ev (k := k) hl hr) := res_dense hl le_rfl hr
  obtain ⟨z, hz⟩ := hd.exists_mem_open (s := {w | ‖1 - w * ev hl hr x‖ < 1})
    (isOpen_lt (by fun_prop) continuous_const) ⟨y, by simp [hy]⟩
  have he : ‖ev hl hr (1 - z * x)‖ < 1 := by rw [map_sub, map_one, map_mul]; exact hz
  obtain ⟨d, e, hde, h⟩ := norm_lt_near hl hr _ he
  refine ⟨d, e, hde, ?_⟩
  intro u v hu huv hv hsub
  have hinv := isUnit_one_sub_of_norm_lt_one (h hu huv hv hsub)
  rw [map_sub, map_one, map_mul, sub_sub_cancel] at hinv
  exact isUnit_of_mul_isUnit_right hinv

theorem unit_at_irrational (hl : l ≤ s) (hr : s ≤ r) (hs : Irrational s)
    {x : R k l r} (hx : x ≠ 0) : IsUnit (ev hl hr x) := by
  have hn := (map_ne_zero_iff _ (ev_inj hl hr)).mpr hx
  obtain ⟨y, _, hy⟩ := approximate_inverse hs hn
  have he := isUnit_one_sub_of_norm_lt_one hy
  rw [sub_sub_cancel] at he
  exact isUnit_of_mul_isUnit_right he

theorem unit_near_irrational (hl : l ≤ s) (hr : s ≤ r) (hs : Irrational s)
    {x : R k l r} (hx : x ≠ 0) :
    ∃ d e : ℝ, s ∈ Set.Ioo d e ∧
      ∀ {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r),
        Set.Icc u v ⊆ Set.Ioo d e → IsUnit (res hu huv hv x) :=
  unit_near hl hr x (unit_at_irrational hl hr hs hx)

/-- The minimum weight of a monomial occurs at an endpoint. -/
theorem min_wt_le (hl : l ≤ s) (hr : s ≤ r) (i : Exp) :
    min (wt l i) (wt r i) ≤ wt s i := by
  rcases le_total (i.2 : ℝ) 0 with hm | hm
  · exact min_le_of_right_le (Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonpos_right hr hm) _))
  exact min_le_of_left_le (Real.exp_le_exp.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_right hl hm) _))

/-- A single finite Laurent polynomial captures every possible leading term
of a nonzero series at every radius. Use a surviving coefficient to make
the relative error small simultaneously at all radii. -/
theorem uniform_approx {x : R k l r} (hx : x ≠ 0) :
    ∃ y : Poly k l r, (cf y).support.Nonempty ∧
      ∀ {t : ℝ} (hl : l ≤ t) (hr : t ≤ r), ‖ev hl hr x - (↑(evalPoly t y) : R k t t)‖ <
        ‖evalPoly t y‖ := by
  obtain ⟨z, i, hi, he, hz⟩ := detecting hx
  have hp : 0 < min (wt l i) (wt r i) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hp
  change dist x (↑y : R k l r) < _ at hy
  rw [dist_eq_norm] at hy
  have hy' : ‖(↑y : R k l r) - x‖ < ‖x‖ := by
    rw [norm_sub_rev, he]
    exact hy.trans_le min_le_max
  have hyi : cf y i ≠ 0 := by
    intro hyi
    have h := (norm_add_le_max _ _).trans_lt (max_lt hy' hz)
    rw [sub_add_sub_cancel, ← Completion.coe_sub, Completion.norm_coe, he] at h
    apply h.not_ge
    apply term_le
    change cf y i - cf z i ≠ 0
    simpa [hyi] using hi
  refine ⟨y, ⟨i, Finsupp.mem_support_iff.mpr hyi⟩, ?_⟩
  intro t hl hr
  rw [← ev_coe hl hr, ← map_sub]
  have hw : wt t i ≤ ‖evalPoly t y‖ := by
    change _ ≤ size (evalPoly t y)
    simpa only [W, max_self] using term_le (evalPoly t y) i hyi
  exact (ev_le hl hr _).trans_lt (hy.trans_le ((min_wt_le hl hr i).trans hw))

/-- A Laurent monomial dominating the error gives an explicit approximate inverse. -/
theorem unit_of_dominant {z : R k s s} {i : Exp} {c : k} (hc : c ≠ 0)
    (he : ‖z - term i c‖ < W s s i) : IsUnit z := by
  let u : R k s s := term (-i) c⁻¹
  have hu : u * term i c = 1 := by
    unfold u
    rw [term_mul, neg_add_cancel, inv_mul_cancel₀ hc]
    exact Completion.coe_one _
  have hnorm : ‖u‖ = wt s (-i) := by
    unfold u
    rw [norm_term _ (inv_ne_zero hc), W, max_self]
  have hpos : 0 < ‖u‖ := hnorm.symm ▸ Real.exp_pos _
  have ha := (norm_mul_le u _).trans_lt (mul_lt_mul_of_pos_left he hpos)
  rw [mul_sub, hu, norm_sub_rev, hnorm, W, max_self, ← wt_add, neg_add_cancel,
    show wt s 0 = 1 by simp [wt]] at ha
  have h := isUnit_one_sub_of_norm_lt_one ha
  rw [sub_sub_cancel] at h
  exact isUnit_of_mul_isUnit_right h

/-- A nonunit has at least two distinct dominant Laurent exponents in
every polynomial approximation with relative error less than one. -/
theorem tie_of_nonunit {z : R k s s} (hz : ¬IsUnit z) (y : Poly k s s)
    (hy : ‖z - (↑y : R k s s)‖ < ‖y‖) :
    ∃ i j, cf y i ≠ 0 ∧ cf y j ≠ 0 ∧ i ≠ j ∧ W s s i = W s s j ∧
      ∀ m, cf y m ≠ 0 → W s s m ≤ W s s i := by
  have hpos := (norm_nonneg _).trans_lt hy
  rcases attains y with h | ⟨i, hi, he⟩
  · exact False.elim (hpos.ne' h)
  have hmax (m : Exp) (hm : cf y m ≠ 0) := (term_le y m hm).trans_eq he
  have hle : W s s i ≤ size (y - mono i (cf y i)) := by
    by_contra! h
    apply hz
    apply unit_of_dominant hi
    have hh : ‖(↑y : R k s s) - term i (cf y i)‖ < W s s i := by
      rw [term, ← Completion.coe_sub, Completion.norm_coe]
      exact h
    have h' := (norm_add_le_max _ _).trans_lt (max_lt (hy.trans_eq he) hh)
    rwa [sub_add_sub_cancel] at h'
  rcases attains (y - mono i (cf y i)) with h | ⟨j, hj, he'⟩
  · exact False.elim ((positive s s i).not_ge (hle.trans_eq h))
  change cf y j - cf (mono i (cf y i) : Poly k s s) j ≠ 0 at hj
  rw [cf_mono] at hj
  split at hj
  · rename_i h
    subst j
    simp at hj
  rename_i hij
  rw [sub_zero] at hj
  exact ⟨i, j, hi, hj, hij, (hle.trans_eq he').antisymm (hmax j hj), hmax⟩

/-- Only finitely many singleton restrictions of a nonzero Laurent series
are nonunits. At all other points it is invertible on some neighbourhood. -/
theorem finite_nonunits {x : R k l r} (hx : x ≠ 0) :
    {t : ℝ | ∃ (hl : l ≤ t) (hr : t ≤ r), ¬IsUnit (ev hl hr x)}.Finite := by
  obtain ⟨y, hy, he⟩ := uniform_approx hx
  let ι := ↥(cf y).support
  have : Nonempty ι := hy.to_subtype
  let v : ι → ℤ × ℤ := Subtype.val
  refine (Radii.finite_ties (l := l) (u := r) v fun _ ↦ Set.toFinite _).subset ?_
  rintro t ⟨hl, hr, ht⟩
  obtain ⟨i, j, hi, hj, hij, heq, hmax⟩ := tie_of_nonunit ht (evalPoly t y) (he hl hr)
  refine ⟨⟨hl, hr⟩, ⟨i, Finsupp.mem_support_iff.mpr hi⟩, ⟨j, Finsupp.mem_support_iff.mpr hj⟩,
    hij, ?_, ?_⟩
  · rw [W, W, max_self, max_self] at heq
    exact Real.exp_eq_exp.mp heq
  intro m
  have hm := hmax m.val (Finsupp.mem_support_iff.mp m.property)
  rw [W, W, max_self, max_self] at hm
  exact Real.exp_le_exp.mp hm

/-- Inverses on the two sides of a cut glue uniquely. -/
theorem unit_of_sides (hl : l ≤ s) (hr : s ≤ r) (x : R k l r)
    (hx : IsUnit (res le_rfl hl hr x)) (hy : IsUnit (res hl hr le_rfl x)) : IsUnit x := by
  obtain ⟨y, he⟩ := hx.exists_left_inv
  obtain ⟨z, he'⟩ := hy.exists_left_inv
  have h : ev hl le_rfl y = ev le_rfl hr z := by
    apply (hx.map (ev hl le_rfl)).mul_left_inj.mp
    rw [← map_mul, he, map_one, cut_comm, ← map_mul, he', map_one]
  obtain ⟨u, hu, _⟩ := glue hl hr y z h
  have hu' : u * x = 1 := res_inj le_rfl hl hr (by rw [map_mul, hu, he, map_one])
  exact isUnit_of_mul_isUnit_right (show IsUnit (u * x) by rw [hu']; exact isUnit_one)

/-- The unit locus detects invertibility on the whole closed interval. -/
theorem unit_iff_all (hlr : l ≤ r) (x : R k l r) :
    IsUnit x ↔ ∀ ⦃t : ℝ⦄ (hl : l ≤ t) (hr : t ≤ r), IsUnit (ev hl hr x) := by
  refine ⟨fun h _ hl hr ↦ h.map _, fun h ↦ ?_⟩
  rcases hlr.eq_or_lt with he | hlt
  · subst r
    simpa only [ev_self] using h le_rfl le_rfl
  let Q (u v : ℝ) := ∀ (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r), IsUnit (res hu huv hv x)
  have hall : Q l r := by
    apply Patching.rational_subdivision hlt
    · intro u v hu hv _ _ q huq hqv hL hR h1 h2 h3
      apply unit_of_sides huq.le hqv.le
      · rw [res_res]
        exact hL hu huq.le (hqv.le.trans hv)
      · rw [res_res]
        exact hR (hu.trans huq.le) hqv.le hv
    intro t ht
    obtain ⟨d, e, hde, hh⟩ := unit_near ht.1 ht.2 x (h ht.1 ht.2)
    exact ⟨Set.Ioo d e, isOpen_Ioo, hde, fun _ _ hu hv huv _ _ hsub _ _ _ ↦ hh hu huv.le hv hsub⟩
  simpa only [res_self] using hall le_rfl hlr le_rfl

/-- The nonunit locus is a finite set of rational radii. Every subinterval
missing it admits an inverse. -/
theorem finite_unit_test {x : R k l r} (hx : x ≠ 0) :
    ∃ S : Finset ℝ, (∀ s ∈ S, s ∈ Set.Icc l r ∧ ∃ q : ℚ, (q : ℝ) = s) ∧
      ∀ {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r),
        IsUnit (res hu huv hv x) ↔ ∀ s ∈ S, s ∉ Set.Icc u v := by
  classical
  let H := finite_nonunits hx
  refine ⟨H.toFinset, ?_, ?_⟩
  · intro t ht
    obtain ⟨hl, hr, h⟩ := H.mem_toFinset.mp ht
    exact ⟨⟨hl, hr⟩, by by_contra hi; exact h (unit_at_irrational hl hr hi hx)⟩
  intro u v hu huv hv
  rw [unit_iff_all huv]
  constructor
  · intro h t ht ht'
    obtain ⟨hl, hr, hn⟩ := H.mem_toFinset.mp ht
    apply hn
    simpa only [ev_res] using h ht'.1 ht'.2
  intro h t ht ht'
  rw [ev_res]
  by_contra hn
  exact h t (H.mem_toFinset.mpr ⟨_, _, hn⟩) ⟨ht, ht'⟩

end ScottishThirty.Annulus
end
