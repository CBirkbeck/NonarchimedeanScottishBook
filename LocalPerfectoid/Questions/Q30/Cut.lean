module

public import LocalPerfectoid.Questions.Q30.Restriction

/-!
# Cutting the ordinary annulus

Restriction to a subinterval is faithful and contractive. At a cut, the
negative powers of T on the left extend to the whole annulus, as do the
nonnegative powers on the right. These two projections glue matching
sections. With the opposite assignment they split the difference map.
All assertions hold for arbitrary real endpoints, including singletons.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace AddMonoidAlgebra
open scoped Classical

variable {k : Type} [Field k] {l r u v s t : ℝ}

section Restriction

/-- Regard a Laurent polynomial as a polynomial on a new interval. -/
def resPoly (u v : ℝ) : Poly k l r →+* Poly k u v := RingHom.id _

theorem resPoly_le (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) (x : Poly k l r) :
    ‖resPoly u v x‖ ≤ ‖x‖ := by
  apply size_le (nonneg x)
  intro i hi
  exact (max_le (wt_le h (h'.trans h'') i) (wt_le (h.trans h') h'' i)).trans (term_le x i hi)

theorem resPoly_cont (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) :
    Continuous (resPoly u v : Poly k l r →+* _) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact resPoly_le h h' h'' x

/-- Restriction to a closed subinterval. -/
def res (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) : R k l r →+* R k u v :=
  Completion.mapRingHom (resPoly u v) (resPoly_cont h h' h'')

theorem res_coe (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) (x : Poly k l r) :
    res h h' h'' (↑x : R k l r) = ↑(resPoly u v x) := Completion.mapRingHom_coe _ _

theorem res_term (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) (i : Exp) (a : k) :
    res h h' h'' (term i a : R k l r) = term i a := res_coe h h' h'' _

theorem res_cont (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) :
    Continuous (res (k := k) h h' h'') := Completion.continuous_map

theorem res_le (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) (x : R k l r) :
    ‖res h h' h'' x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (res_cont h h' h'').norm continuous_norm) ?_
  intro y
  rw [res_coe, Completion.norm_coe, Completion.norm_coe]
  exact resPoly_le h h' h'' y

theorem ev_res (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) (hu : u ≤ s) (hv : s ≤ v)
    (x : R k l r) : ev hu hv (res h h' h'' x) = ev (h.trans hu) (hv.trans h'') x := by
  refine Completion.induction_on x (isClosed_eq ((ev_cont hu hv).comp (res_cont h h' h''))
    (ev_cont (h.trans hu) (hv.trans h''))) ?_
  intro y
  rw [res_coe, ev_coe, ev_coe]
  rfl

theorem res_inj (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) :
    Function.Injective (res (k := k) h h' h'') := by
  intro x y he
  apply ev_inj h (h'.trans h'')
  simpa only [ev_res] using congrArg (ev le_rfl h') he

theorem res_dense (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) :
    DenseRange (res (k := k) h h' h'') := by
  intro x
  refine closure_mono ?_ (Completion.denseRange_coe x)
  rintro _ ⟨y, rfl⟩
  exact ⟨↑(resPoly l r y), res_coe h h' h'' _⟩

theorem res_res {a b : ℝ} (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) (x : R k l r) :
    res ha hab hb (res h h' h'' x) = res (h.trans ha) hab (hb.trans h'') x := by
  apply ev_inj le_rfl hab
  rw [ev_res, ev_res, ev_res]

theorem res_self (h : l ≤ r) (x : R k l r) : res le_rfl h le_rfl x = x := by
  apply ev_inj le_rfl h
  rw [ev_res]

/-- Joint restriction is isometric. -/
theorem norm_cut (hl : l ≤ t) (hr : t ≤ r) (x : R k l r) :
    ‖x‖ = max ‖res le_rfl hl hr x‖ ‖res hl hr le_rfl x‖ := by
  apply le_antisymm _ (max_le (res_le ..) (res_le ..))
  rw [endpoints (hl.trans hr) x]
  apply max_le_max
  · simpa only [ev_res] using ev_le le_rfl hl (res le_rfl hl hr x)
  · simpa only [ev_res] using ev_le hr le_rfl (res hl hr le_rfl x)

end Restriction

section Projection
variable {p : Exp → Prop}

/-- Retain a set of exponents and change intervals. -/
def projPoly (p : Exp → Prop) (u v : ℝ) : Poly k l r →+ Poly k u v where
  toFun x := ofCoeff ((cf x).filter p)
  map_zero' := by
    change ofCoeff (Finsupp.filter p (0 : Exp →₀ k)) = 0
    rw [Finsupp.filter_zero]
    rfl
  map_add' x y := by
    change ofCoeff (Finsupp.filter p (cf x + cf y)) = _
    rw [Finsupp.filter_add, ofCoeff_add]
    rfl

theorem projPoly_le (hw : ∀ i, p i → W u v i ≤ W l r i) (x : Poly k l r) :
    ‖projPoly p u v x‖ ≤ ‖x‖ := by
  apply size_le (nonneg x)
  intro i hi
  change (cf x).filter p i ≠ 0 at hi
  rw [Finsupp.filter_apply] at hi
  split at hi
  · rename_i hp
    exact (hw i hp).trans (term_le x i hi)
  · contradiction

theorem projPoly_cont (hw : ∀ i, p i → W u v i ≤ W l r i) :
    Continuous (projPoly p u v : Poly k l r →+ _) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact projPoly_le hw x

/-- The projection extends if the target weight on all retained terms
is at most the source weight. -/
def proj (hw : ∀ i, p i → W u v i ≤ W l r i) : R k l r →+ R k u v :=
  (projPoly p u v).completion (projPoly_cont hw)

theorem proj_cont (hw : ∀ i, p i → W u v i ≤ W l r i) :
    Continuous (proj (k := k) hw) :=
  AddMonoidHom.continuous_completion _ _

theorem proj_coe (hw : ∀ i, p i → W u v i ≤ W l r i) (x : Poly k l r) :
    proj hw (↑x : R k l r) = ↑(projPoly p u v x) :=
  AddMonoidHom.completion_coe _ _ _

theorem proj_le (hw : ∀ i, p i → W u v i ≤ W l r i) (x : R k l r) :
    ‖proj hw x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (proj_cont hw).norm continuous_norm) ?_
  intro y
  rw [proj_coe, Completion.norm_coe, Completion.norm_coe]
  exact projPoly_le hw y

/-- The projection on a single interval. -/
def keep (p : Exp → Prop) : R k l r →+ R k l r :=
  proj (p := p) fun _ _ ↦ le_rfl

theorem keep_add_not (p : Exp → Prop) (x : R k l r) :
    keep p x + keep (fun i ↦ ¬p i) x = x := by
  unfold keep
  refine Completion.induction_on x (isClosed_eq ((proj_cont _).add (proj_cont _)) continuous_id) ?_
  intro y
  rw [proj_coe, proj_coe, ← Completion.coe_add]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  have he (q : Exp → Prop) : cf (projPoly q l r y) i = if q i then cf y i else 0 :=
    Finsupp.filter_apply q (cf y) i
  change cf (projPoly p l r y) i + cf (projPoly (fun j ↦ ¬p j) l r y) i = cf y i
  rw [he, he]
  by_cases hi : p i <;> simp [hi]

theorem ev_proj (hw : ∀ i, p i → W u v i ≤ W l r i)
    (hu : u ≤ s) (hv : s ≤ v) (hl : l ≤ s) (hr : s ≤ r) (x : R k l r) :
    ev hu hv (proj hw x) = keep p (ev hl hr x) := by
  unfold keep
  refine Completion.induction_on x (isClosed_eq ((ev_cont hu hv).comp (proj_cont hw))
    ((proj_cont _).comp (ev_cont hl hr))) ?_
  intro y
  rw [proj_coe, ev_coe, ev_coe, proj_coe]
  rfl

theorem nonneg_weight (hu : u ≤ r) (hv : v ≤ r) (i : Exp) (hi : 0 ≤ i.2) :
    W u v i ≤ W l r i := by
  have h (x : ℝ) (hx : x ≤ r) : wt x i ≤ wt r i :=
    Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right hx (by exact_mod_cast hi)) _)
  exact (max_le (h _ hu) (h _ hv)).trans (le_max_right _ _)

theorem neg_weight (hu : l ≤ u) (hv : l ≤ v) (i : Exp) (hi : ¬0 ≤ i.2) :
    W u v i ≤ W l r i := by
  have h (x : ℝ) (hx : l ≤ x) : wt x i ≤ wt l i :=
    Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonpos_right hx
        (Int.cast_nonpos.mpr (le_of_not_ge hi))) _)
  exact (max_le (h _ hu) (h _ hv)).trans (le_max_left _ _)

end Projection

theorem ev_self (x : R k t t) : ev le_rfl le_rfl x = x :=
  res_self le_rfl x

/-- The two contractive additive lifts splitting the difference at a real cut. -/
theorem split_difference (hl : l ≤ t) (hr : t ≤ r) :
    ∃ (L : R k t t →+ R k l t) (U : R k t t →+ R k t r),
      (∀ z, ‖L z‖ ≤ ‖z‖) ∧ (∀ z, ‖U z‖ ≤ ‖z‖) ∧
      ∀ z, ev hl le_rfl (L z) - ev le_rfl hr (U z) = z := by
  refine ⟨proj (p := fun i ↦ 0 ≤ i.2) (nonneg_weight hl le_rfl),
    -proj (p := fun i ↦ ¬0 ≤ i.2) (neg_weight le_rfl hr), proj_le _, ?_, ?_⟩
  · intro z
    rw [AddMonoidHom.neg_apply, norm_neg]
    exact proj_le _ _
  intro z
  rw [AddMonoidHom.neg_apply, map_neg, sub_neg_eq_add, ev_proj _ _ _ le_rfl le_rfl,
    ev_proj _ _ _ le_rfl le_rfl, ev_self, keep_add_not]

/-- Splice the negative part of the left series and the nonnegative
part of the right series into a single series on the union. -/
def splice (hl : l ≤ t) (hr : t ≤ r) (x : R k l t) (y : R k t r) : R k l r :=
  proj (p := fun i ↦ ¬0 ≤ i.2) (neg_weight le_rfl (hl.trans hr)) x +
    proj (p := fun i ↦ 0 ≤ i.2) (nonneg_weight (hl.trans hr) le_rfl) y

theorem splice_le (hl : l ≤ t) (hr : t ≤ r) (x : R k l t) (y : R k t r) :
    ‖splice hl hr x y‖ ≤ max ‖x‖ ‖y‖ :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (proj_le ..) (proj_le ..))

theorem cut_comm (hl : l ≤ t) (hr : t ≤ r) (x : R k l r) :
    ev hl le_rfl (res le_rfl hl hr x) = ev le_rfl hr (res hl hr le_rfl x) := by
  rw [ev_res, ev_res]

/-- Matching ordinary sections glue, with no loss of norm. -/
theorem glue (hl : l ≤ t) (hr : t ≤ r) (x : R k l t) (y : R k t r)
    (hxy : ev hl le_rfl x = ev le_rfl hr y) :
    ∃ z : R k l r, res le_rfl hl hr z = x ∧ res hl hr le_rfl z = y := by
  refine ⟨splice hl hr x y, ?_, ?_⟩
  · apply ev_inj hl le_rfl
    rw [ev_res, splice, map_add, ev_proj _ _ _ hl le_rfl, ev_proj _ _ _ le_rfl hr,
      ← hxy, add_comm, keep_add_not]
  · apply ev_inj le_rfl hr
    rw [ev_res, splice, map_add, ev_proj _ _ _ hl le_rfl, ev_proj _ _ _ le_rfl hr,
      hxy, add_comm, keep_add_not]

/-- Powers of a monomial multiply the two endpoint bounds by different
factors. This estimate needs no multiplicativity theorem for infinite sums. -/
theorem shift_estimate (hlr : l ≤ r) (i : Exp) (x : R k l r) (n : ℕ) :
    ‖term i 1 ^ n * x‖ ≤ max (wt l i ^ n * ‖ev le_rfl hlr x‖)
      (wt r i ^ n * ‖ev hlr le_rfl x‖) := by
  have h {u : ℝ} (hu : l ≤ u) (hv : u ≤ r) :
      ‖ev hu hv (term i 1 ^ n * x)‖ ≤ wt u i ^ n * ‖ev hu hv x‖ := by
    rw [map_mul, map_pow, ev_term]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [norm_term i one_ne_zero, W, max_self] using
      norm_pow_le (term i 1 : R k u u) n
  rw [endpoints hlr (term i 1 ^ n * x)]
  exact max_le_max (h _ _) (h _ _)

/-- On the left side of a rational cut, multiplication by `π^H T^D`
preserves the cut weight and strictly decreases the other endpoint weight. -/
theorem left_decay (hl : l < t) (H : ℤ) (D : ℕ) (hD : 0 < D) (ht : t * D = (H : ℝ)) :
    let i : Exp := (H, D)
    0 < wt l i ∧ wt l i < 1 ∧
      ‖ev hl.le le_rfl (term (-i) 1 : R k l t)‖ = 1 ∧
      ∀ (x : R k l t) (n : ℕ),
        ‖term i 1 ^ n * x‖ ≤ max ‖ev hl.le le_rfl x‖ (wt l i ^ n * ‖x‖) := by
  intro i
  have h : wt t i = 1 := by simp [i, wt, ht]
  refine ⟨Real.exp_pos _, ?_, ?_, ?_⟩
  · apply Real.exp_lt_one_iff.mpr
    simp only [i, Int.cast_natCast, ← ht]
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_neg.mpr (mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hD))
  · rw [ev_term, norm_term _ one_ne_zero, W, max_self]
    simp [i, wt, ht]
  intro x n
  have he := shift_estimate hl.le i x n
  rw [h, one_pow, one_mul, max_comm] at he
  exact he.trans (max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (ev_le ..) (pow_nonneg (Real.exp_pos _).le _)))

/-- On the right side use the inverse monomial. -/
theorem right_decay (hr : t < r) (H : ℤ) (D : ℕ) (hD : 0 < D) (ht : t * D = (H : ℝ)) :
    let i : Exp := -(H, (D : ℤ))
    0 < wt r i ∧ wt r i < 1 ∧
      ‖ev le_rfl hr.le (term (-i) 1 : R k t r)‖ = 1 ∧
      ∀ (x : R k t r) (n : ℕ),
        ‖term i 1 ^ n * x‖ ≤ max ‖ev le_rfl hr.le x‖ (wt r i ^ n * ‖x‖) := by
  intro i
  have h : wt t i = 1 := by simp [i, wt, ht]
  refine ⟨Real.exp_pos _, ?_, ?_, ?_⟩
  · apply Real.exp_lt_one_iff.mpr
    simp only [i, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Int.cast_natCast, neg_neg,
      mul_neg, ← ht, ← sub_eq_add_neg]
    exact sub_neg.mpr (mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hD))
  · rw [ev_term, norm_term _ one_ne_zero, W, max_self]
    simp [i, wt, ht]
  intro x n
  have he := shift_estimate hr.le i x n
  rw [h, one_pow, one_mul] at he
  exact he.trans (max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (ev_le ..) (pow_nonneg (Real.exp_pos _).le _)))

end ScottishThirty.Annulus
end
