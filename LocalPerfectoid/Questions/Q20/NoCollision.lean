module

public import LocalPerfectoid.Questions.Q20.SwanDivision
public import LocalPerfectoid.Questions.Q20.TwentyImproved
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Branch separation over an absolutely integrally closed ring

Two distinct field-valued homomorphisms of a finite local Swan algebra
cannot agree on the base. A valuation dominating the first branch gives
a largest possible difference. Cutting a split equation at that difference,
then taking a sufficiently high root of the product of the crossing
differences, would give a strictly larger one.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function TauCeti

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

/-- The summand on one side of a two-piece cover lifts through a
radical condition, without cancelling a possible zero divisor. -/
theorem split_supported (hs : SwanSeminormal S) (f g : S →+* K)
    {u w a : S} (hu : f u = 0) (hw : g w = 0) (hm : u * w = 0)
    (ha : a ∈ (Ideal.span {u} ⊔ Ideal.span {w} : Ideal S).radical)
    (hf : f a ≠ 0) (hg : g a ≠ 0) :
    ∃ z : S, f z = f a ∧ g z = 0 := by
  have := reduced_of_swan hs
  obtain ⟨m, h⟩ := ha
  have ha' : a ^ (m + 1) ∈ (Ideal.span {u} ⊔ Ideal.span {w} : Ideal S) := by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ h
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp ha'
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hz : (w * s) * a ^ (m + 1) = (w * s) * (w * s) := by
    rw [← e, mul_add, mul_mul_mul_comm w s u r, mul_comm w u, hm, zero_mul, zero_add]
  have hpow (k : ℕ) : (w * s) ^ (k + 1) = (w * s) * (a ^ (m + 1)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k + 1), ih, mul_right_comm, ← hz, mul_assoc, ← pow_succ']
  have hh : (w * s) ^ (2 * m + 1) = (a ^ m) ^ (2 * m + 1 + 1) * (w * s) := by
    rw [hpow, mul_comm, ← pow_mul, ← pow_mul, show (m + 1) * (2 * m) = m * (2 * m + 1 + 1) by ring]
  obtain ⟨z, hz, _⟩ := hs.divide (Nat.succ_pos _) hh
  have hx : f (w * s) = f a ^ (m + 1) := by
    simpa only [map_add, map_mul, hu, zero_mul, zero_add, map_pow] using congrArg f e
  refine ⟨z, mul_left_cancel₀ (pow_ne_zero m hf) ?_, mul_left_cancel₀ (pow_ne_zero m hg) ?_⟩
  · rw [← pow_succ, ← map_pow, ← map_mul, hz, hx]
  · rw [mul_zero, ← map_pow, ← map_mul, hz, map_mul, hw, zero_mul]

variable [Algebra R S]

/-- The product of the crossing differences vanishes whenever both
subproducts vanish, even if some labels are repeated. -/
theorem crossing_mem {ι : Type} (U V : Finset ι) (r : ι → R) (b : S)
    {a : R} {n : ℕ}
    (ha : a ^ n = ∏ t ∈ U ×ˢ V, (r t.1 - r t.2)) :
    algebraMap R S a ∈ (Ideal.span {∏ i ∈ U, (b - algebraMap R S (r i))} ⊔
      Ideal.span {∏ j ∈ V, (b - algebraMap R S (r j))} : Ideal S).radical := by
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro Q ⟨h, hQ⟩
  obtain ⟨i, hi, h₁⟩ := Ideal.IsPrime.prod_mem_iff.mp
    ((le_sup_left.trans h) (Ideal.mem_span_singleton_self _))
  obtain ⟨j, hj, h₂⟩ := Ideal.IsPrime.prod_mem_iff.mp
    ((le_sup_right.trans h) (Ideal.mem_span_singleton_self _))
  apply hQ.mem_of_pow_mem n
  rw [← map_pow, ha, map_prod]
  apply Ideal.IsPrime.prod_mem_iff.mpr
  refine ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_left] using Q.sub_mem h₂ h₁

variable [IsAbsolutelyIntegrallyClosed R]

omit [IsAbsolutelyIntegrallyClosed R] in
private theorem eval_label {ι : Type} [Fintype ι] (r : ι → R) (b : S)
    (h : ∏ i, (b - algebraMap R S (r i)) = 0) (f : S →+* K) :
    ∃ i, f b = f (algebraMap R S (r i)) := by
  have he := congrArg f h
  rw [map_prod, map_zero] at he
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp he
  rw [map_sub, sub_eq_zero] at hi
  exact ⟨i, hi⟩

private theorem enlarge_gap (hs : SwanSeminormal S) (f g : S →+* K)
    (he : f.comp (algebraMap R S) = g.comp (algebraMap R S))
    (W : ValuationSubring K) (b : S) (hb : IsIntegral R b)
    (hne : f b ≠ g b) (hsmall : W.valuation (f b - g b) < 1) :
    ∃ z : S, W.valuation (f b - g b) < W.valuation (f z - g z) := by
  classical
  let v := W.valuation
  let d := v (f b - g b)
  have hd : 0 < d := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr (sub_ne_zero.mpr hne))
  obtain ⟨n, r, hr⟩ := Split.split_integral b hb
  let j := algebraMap R S
  let F := f.comp j
  let P : Fin n → Prop := fun i ↦ v (f b - F (r i)) < d
  let U := Finset.univ.filter P
  let V := Finset.univ.filter (fun i ↦ ¬ P i)
  let u := ∏ i ∈ U, (b - j (r i))
  let w := ∏ i ∈ V, (b - j (r i))
  have huw : u * w = 0 :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ P (fun i ↦ b - j (r i))).trans hr
  have hu : f u = 0 := by
    obtain ⟨i, hi⟩ := eval_label r b hr f
    have hie : f b = F (r i) := hi
    have hpi : P i := by
      unfold P
      rw [← hie, sub_self, map_zero]
      exact hd
    unfold u
    rw [map_prod]
    exact Finset.prod_eq_zero_iff.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, by rw [map_sub, sub_eq_zero]; exact hi⟩
  have hw : g w = 0 := by
    obtain ⟨i, hi⟩ := eval_label r b hr g
    have hie : g b = F (r i) := hi.trans (DFunLike.congr_fun he.symm _)
    have hpi : ¬ P i := by
      unfold P
      rw [← hie]
      exact lt_irrefl _
    unfold w
    rw [map_prod]
    exact Finset.prod_eq_zero_iff.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, by rw [map_sub, sub_eq_zero]; exact hi⟩

  let T := U ×ˢ V
  let D : Fin n × Fin n → R := fun t ↦ r t.1 - r t.2
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq
    (∏ t ∈ T, D t) (Nat.succ_pos T.card)
  have ht (t) (ht : t ∈ T) : d ≤ v (F (D t)) := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp ht
    by_contra! h
    have hi' : v (f b - F (r t.1)) < d := (Finset.mem_filter.mp hi).2
    change v (F (r t.1 - r t.2)) < d at h
    rw [map_sub] at h
    apply (Finset.mem_filter.mp hj).2
    rw [v.map_sub_swap] at h
    have hv := v.map_sub_lt hi' h
    simpa only [sub_sub_sub_cancel_right] using hv
  have ha' : d < v (F a) := by
    by_contra! h
    have hpow := (pow_le_pow_left₀ zero_le h (T.card + 1)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hd hsmall (Nat.lt_succ_self _))
    rw [← map_pow, ← map_pow, ha, map_prod, map_prod] at hpow
    apply hpow.not_ge
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hd.le) ht
  have hf : f (j a) ≠ 0 := (map_ne_zero v).mp (hd.trans ha').ne'
  have hg : g (j a) ≠ 0 := (DFunLike.congr_fun he a : f (j a) = g (j a)) ▸ hf
  obtain ⟨z, hz, hz'⟩ := split_supported hs f g hu hw huw (crossing_mem U V r b ha) hf hg
  exact ⟨z, by rw [hz, hz', sub_zero]; exact ha'⟩

variable [IsLocalRing S] [Module.Finite R S]

/-- Any field-valued pair above a common base point is equal in a local
finite Swan-seminormal algebra over an absolutely integrally closed base. -/
theorem no_collision (hs : SwanSeminormal S) (f g : S →+* K)
    (he : f.comp (algebraMap R S) = g.comp (algebraMap R S)) : f = g := by
  classical
  by_contra h
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ g b := not_forall.mp (mt (fun hx ↦ RingHom.ext hx) h)
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let v := W.valuation
  let F : S →+* W := f.codRestrict W.toSubring hW
  have hsmall (x : S) : v (f x - g x) < 1 := by
    obtain ⟨n, r, hr⟩ := Split.split_integral x (Algebra.IsIntegral.isIntegral (R := R) x)
    obtain ⟨i, hi⟩ := eval_label r x hr g
    let a := algebraMap R S (r i)
    have he' : g x = f a := hi.trans (DFunLike.congr_fun he.symm _)
    have h0 : g (x - a) = 0 := (map_sub g _ _).trans (sub_eq_zero.mpr hi)
    have hm : F (x - a) ∈ IsLocalRing.maximalIdeal W := by
      intro hunit
      exact ((hlocal.map_nonunit _ hunit).map g).ne_zero h0
    have ht : v (f (x - a)) < 1 := (W.valuation_lt_one_iff _).mp hm
    rwa [map_sub f, ← he'] at ht
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let T := insert b (Finset.univ.image r)
  obtain ⟨a, _, ha⟩ := T.exists_max_image (fun x ↦ v (f x - g x)) ⟨b, Finset.mem_insert_self ..⟩
  have hsup (x : S) : v (f x - g x) ≤ v (f a - g a) := by
    have hx : x ∈ Submodule.span R (Set.range r) := hr.ge (Submodule.mem_top)
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ha _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact v.map_add_le hx hy
    | smul c x _ hx =>
      have hfg : g (algebraMap R S c) = f (algebraMap R S c) := DFunLike.congr_fun he.symm c
      rw [Algebra.smul_def, map_mul, map_mul, hfg, ← mul_sub, map_mul]
      exact (mul_le_mul_of_nonneg_right ((W.valuation_le_one_iff _).mpr (hW _)) zero_le).trans
        (by rw [one_mul]; exact hx)
  have hne : f a ≠ g a := by
    intro he'
    have ht := hsup b
    rw [he', sub_self, map_zero] at ht
    exact hb (sub_eq_zero.mp (v.zero_iff.mp (le_antisymm ht zero_le)))
  obtain ⟨z, hz⟩ := enlarge_gap hs f g he W a (Algebra.IsIntegral.isIntegral a) hne (hsmall a)
  exact hz.not_ge (hsup z)

end ScottishTwenty.Ordinary
end
