module

public import LocalPerfectoid.Shared.TameField
public import LocalPerfectoid.Shared.TameRoot
public import LocalPerfectoid.Shared.TameResidue
public import LocalPerfectoid.Shared.TameFinite
public import LocalPerfectoid.Shared.TameBase
public import LocalPerfectoid.Shared.TameConcrete

@[expose] public section

/-!
# Intrinsic description of the completed tame field

We identify the completed Puiseux field with the closure of the union of
the subextensions whose value group has finite index prime to the characteristic
over the base value group. The main step approximates an element of such
an extension by a tame monomial in the same extension.
-/

open Polynomial IntermediateField

namespace ScottishBookTame

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem norm_one_of_near_one {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h' : ‖x + -1‖ < max ‖x‖ ‖(-1 : K)‖ := by
    rw [← sub_eq_add_neg, norm_neg, norm_one]
    exact h.trans_le (le_max_right _ _)
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max h'

private theorem norm_zpow_sub_one_le {x : K} (h : ‖x‖ = 1) (m : ℤ) :
    ‖x ^ m - 1‖ ≤ ‖x - 1‖ := by
  have h' : ∀ n : ℕ, ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have eq : x ^ (n + 1) - 1 = x ^ n * (x - 1) + (x ^ n - 1) := by
        rw [pow_succ, mul_sub, mul_one, sub_add_sub_cancel]
      rw [eq]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_mul, norm_pow, h, one_pow, one_mul]
      exact max_le le_rfl ih
  have hx : x ≠ 0 := norm_pos_iff.mp (by simpa only [h] using zero_lt_one' ℝ)
  cases m with
  | ofNat m => simpa using h' m
  | negSucc m =>
    rw [zpow_negSucc, ← one_div, div_sub_one (pow_ne_zero _ hx), norm_div, norm_pow, h, one_pow,
      div_one, norm_sub_rev]
    exact h' _

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Principal units whose e-th power lies in a closed subfield themselves lie in
that subfield when e is prime to p. The Bézout coefficients for e and p^n
approximate the root without requiring a Hensel lemma. -/
private theorem root_mem_closed {L : Subfield K} (hc : IsClosed (L : Set K)) {e : ℕ}
    (hp : e.Coprime p) {x : K} (hx : ‖x - 1‖ < 1) (he : x ^ e ∈ L) : x ∈ L := by
  have hn := norm_one_of_near_one hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by simpa only [hn] using zero_lt_one' ℝ)
  rw [← SetLike.mem_coe, ← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hnε⟩ := exists_pow_lt_of_lt_one hε hx
  obtain ⟨a, b, h⟩ := (hp.pow_right n).isCoprime
  have h' : (e : ℤ) * a + b * ((p ^ n : ℕ) : ℤ) = 1 := by
    rw [mul_comm (e : ℤ)]
    exact h
  refine ⟨(x ^ e) ^ a, L.zpow_mem he _, ?_⟩
  have heq : x - (x ^ e) ^ a = (x ^ e) ^ a * ((x ^ b - 1) ^ (p ^ n)) := by
    rw [sub_pow_char_pow, one_pow, mul_sub, mul_one, ← zpow_natCast x e,
      ← zpow_natCast (x ^ b) (p ^ n), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx0, h',
      zpow_one]
  rw [dist_eq_norm, heq, norm_mul, norm_zpow, norm_pow, hn, one_pow, one_zpow, one_mul,
    norm_pow]
  exact lt_of_le_of_lt ((pow_le_pow_left₀ (norm_nonneg _) (norm_zpow_sub_one_le hn b) _).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hx.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le))
    hnε


variable [IsAlgClosed K]

/-- Extract a prime-to-p root in the principal units of a closed subfield. -/
private theorem principal_root {L : Subfield K} (hc : IsClosed (L : Set K)) {e : ℕ}
    (hp : e.Coprime p) {x : K} (hx : ‖x - 1‖ < 1) (hl : x ∈ L) :
    ∃ y ∈ L, y ^ e = x ∧ ‖y - 1‖ < 1 := by
  let P : K[X] := X ^ e - C x
  have hd : P.derivative.eval 1 = (e : K) := by simp [P, derivative_X_pow]
  have hne : (e : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hp.symm
  have hn : ‖P.derivative.eval 1‖ = 1 := by
    rw [hd]
    exact norm_constant p (natCast_mem (constants p K) e) hne
  obtain ⟨y, hy, hclose⟩ := near_root P 1 (hd ▸ hne)
  have hye : y ^ e = x := by simpa [P, sub_eq_zero] using hy
  have hyc : ‖y - 1‖ < 1 := by
    rw [norm_sub_rev]
    refine hclose.trans_lt ?_
    rw [hn, div_one]
    rw [norm_sub_rev] at hx
    simpa [P] using hx
  exact ⟨y, root_mem_closed p hc hp hyc (by rwa [hye]), hye, hyc⟩

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem mem_constants_of_pow {x : K} {e : ℕ} (he : 0 < e)
    (hx : x ^ e ∈ constants p K) : x ∈ constants p K := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  exact IsIntegral.of_pow (R := ZMod p) he hx

omit [IsUltrametricDist K] in
private theorem monomial_mem {e : ℕ} (he : 0 < e) (hp : e.Coprime p)
    {t c y : K} (ht : t ≠ 0) (hc : c ∈ constants p K) {m : ℤ}
    (hy : y ^ e = c * t ^ m) : y ∈ tameRat p t := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t he
  have hu0 : u ≠ 0 := fun h => ht (by rw [← hu, h, zero_pow he.ne'])
  have hu' : u ∈ tameRat p t := Subfield.subset_closure <|
    show u ∈ {x : K | x ∈ constants p K ∨ ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ x ^ e = t}
      from Or.inr ⟨e, he, hp, hu⟩
  have hconst : y / u ^ m ∈ constants p K := by
    apply mem_constants_of_pow p he
    rw [div_pow, hy, ← zpow_natCast (u ^ m) e, ← zpow_mul, mul_comm m,
      zpow_mul, zpow_natCast, hu, mul_div_cancel_right₀ _ (zpow_ne_zero _ ht)]
    exact hc
  have hratio : y / u ^ m ∈ tameRat p t := by
    apply Subfield.subset_closure
    exact Or.inl hconst
  have hmem := mul_mem hratio ((tameRat p t).zpow_mem hu' m)
  rwa [div_mul_cancel₀ _ (zpow_ne_zero _ hu0)] at hmem

variable (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
  (hd : Dense {x : K | IsAlgebraic (Subfield.closure ({t} : Set K)) x})

include ht ht' hd

/-- The leading monomial of each element can be chosen in the original subfield,
even when that subfield does not contain all the constants. -/
private theorem initial_monomial (L : Subfield K) (hc : IsClosed (L : Set K))
    (htL : t ∈ L) {e : ℕ} (he : 0 < e) (hp : e.Coprime p)
    {x : K} (hx : x ∈ L) (hx0 : x ≠ 0) {m : ℤ} (hm : ‖x‖ ^ e = ‖t‖ ^ m) :
    ∃ y ∈ L, y ∈ tameRat p t ∧ ‖x - y‖ < ‖x‖ := by
  let a := x ^ e / t ^ m
  have ha : a ∈ L := L.div_mem (L.pow_mem hx _) (L.zpow_mem htL _)
  have ht0 : t ≠ 0 := norm_pos_iff.mp ht
  have hn : ‖a‖ = 1 := by
    unfold a
    rw [norm_div, norm_pow, norm_zpow, hm, div_self (zpow_ne_zero _ ht.ne')]
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by simpa only [hn] using zero_lt_one' ℝ)
  obtain ⟨c, hcc, hcl, hac⟩ := residue_constant p t ht ht' hd L hc a ha hn
  have hca : ‖c / a - 1‖ < 1 := by
    rw [div_sub_one ha0, norm_div, hn, div_one, norm_sub_rev]
    exact hac
  obtain ⟨u, hu, hue, hun⟩ := principal_root p hc hp hca (L.div_mem hcl ha)
  refine ⟨x * u, L.mul_mem hx hu, monomial_mem p he hp ht0 hcc (m := m) ?_, ?_⟩
  · rw [mul_pow, hue]
    have hxa : x ^ e = a * t ^ m := (div_mul_cancel₀ _ (zpow_ne_zero _ ht0)).symm
    rw [hxa, mul_comm a, mul_assoc, mul_div_cancel₀ _ ha0, mul_comm]
  · rw [← mul_one x, mul_assoc, one_mul, ← mul_sub, norm_mul, norm_sub_rev, mul_one]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hx0) hun

/-- Every value has denominator dividing one fixed positive integer e. -/
def ValueBound (t : K) (e : ℕ) (L : Subfield K) : Prop :=
  ∀ x ∈ L, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ e = ‖t‖ ^ m

omit ht ht' hd [IsAlgClosed K] in
theorem ValueBound.closure {e : ℕ} {L : Subfield K} (hv : ValueBound t e L) :
    ValueBound t e L.topologicalClosure := by
  intro z hz hz'
  have hzc : z ∈ _root_.closure (L : Set K) := hz
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hzc _ (norm_pos_iff.mpr hz')
  rw [dist_eq_norm, sub_eq_add_neg] at hd
  have hn : ‖z‖ = ‖x‖ := by
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (hd.trans_le (le_max_left _ ‖-x‖))
  have hxn : x ≠ 0 := norm_pos_iff.mp (hn ▸ norm_pos_iff.mpr hz')
  rw [hn]
  exact hv x hx hxn

omit ht ht' hd [IsAlgClosed K] [IsUltrametricDist K] in
private theorem strict_step (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    {e : ℕ} (he : 0 < e) {L : Subfield K} (hv : ValueBound t e L)
    {x y : K} (hx : x ∈ L) (hy : y ∈ L) (h : ‖y‖ < ‖x‖) :
    ‖y‖ ^ e ≤ ‖x‖ ^ e * ‖t‖ := by
  have hx0 := (norm_nonneg y).trans_lt h
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero, zero_pow he.ne']
    exact mul_nonneg (pow_nonneg hx0.le _) ht.le
  obtain ⟨m,hm⟩ := hv x hx (norm_pos_iff.mp hx0)
  obtain ⟨n,hn⟩ := hv y hy hy0
  have hmn : m < n := by
    apply (zpow_right_strictAnti₀ ht ht').lt_iff_gt.mp
    rw [← hm, ← hn]
    exact pow_lt_pow_left₀ h (norm_nonneg _) he.ne'
  rw [hm, hn, ← zpow_add_one₀ ht.ne']
  exact (zpow_right_strictAnti₀ ht ht').antitone (Int.add_one_le_iff.mpr hmn)

private theorem approximate (L : Subfield K) (hc : IsClosed (L : Set K)) (htL : t ∈ L)
    {e : ℕ} (he : 0 < e) (hp : e.Coprime p) (hv : ValueBound t e L) (n : ℕ) :
    ∀ x ∈ L, ∃ y ∈ tameRat p t, ‖x - y‖ ^ e ≤ ‖x‖ ^ e * ‖t‖ ^ n := by
  induction n with
  | zero =>
    intro x _
    exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨0, zero_mem _, by simp [hx0, zero_pow he.ne']⟩
    obtain ⟨m, hm⟩ := hv x hx hx0
    obtain ⟨a, ha, ha', h⟩ := initial_monomial p t ht ht' hd L hc htL he hp hx hx0 hm
    obtain ⟨b, hb, hb'⟩ := ih (x - a) (L.sub_mem hx ha)
    refine ⟨a + b, add_mem ha' hb, ?_⟩
    rw [← sub_sub, pow_succ', ← mul_assoc]
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (strict_step t ht ht' he hv hx (L.sub_mem hx ha) h) (pow_nonneg ht.le _))

theorem ramification_le (L : Subfield K) (htL : t ∈ L) {e : ℕ}
    (he : 0 < e) (hp : e.Coprime p) (hv : ValueBound t e L) : L ≤ tame p t := by
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0.symm ▸ zero_mem _
  have hpos : 0 < ‖x‖ ^ e := pow_pos (norm_pos_iff.mpr hx0) _
  change x ∈ closure (tameRat p t : Set K)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hε e) hpos) ht'
  obtain ⟨y, hy, h⟩ := approximate p t ht ht' hd L.topologicalClosure
    L.isClosed_topologicalClosure (L.le_topologicalClosure htL) he hp
    (hv.closure t) n x (L.le_topologicalClosure hx)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ e hε.le
  rw [lt_div_iff₀ hpos, mul_comm] at hn
  exact h.trans_lt hn

omit hd [IsAlgClosed K] in
theorem stage_values {e : ℕ} (he : 0 < e) {u : K} (hu : u ^ e = t) :
    ValueBound t e (adjoin (constants p K) ({u} : Set K)).toSubfield := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr fun h => ht.ne'
    (by rw [← hu, h, zero_pow he.ne', norm_zero])
  have hu1 : ‖u‖ < 1 := (pow_lt_one_iff_of_nonneg hu0.le he.ne').mp (by rwa [← norm_pow, hu])
  intro x hx hxn
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hx
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.mp hxn
  obtain ⟨i, _, hi⟩ := norm_poly_constant p u hu0 hu1 P (fun h => hP (by rw [h, map_zero]))
  obtain ⟨j, _, hj⟩ := norm_poly_constant p u hu0 hu1 Q (fun h => hQ (by rw [h, map_zero]))
  refine ⟨(i : ℤ) - j, ?_⟩
  rw [norm_div, hi, hj, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i, Nat.mul_comm j,
    pow_mul, pow_mul, ← norm_pow, hu, zpow_sub₀ ht.ne', zpow_natCast, zpow_natCast]

/-- Union of the finite extensions of F inside K whose ramification index
is prime to p. The condition on norms allows a multiple of the index. -/
def tameUnion (p : ℕ) (t : K) (F : Subfield K) : Set K :=
  {z | ∃ L : IntermediateField F K, FiniteDimensional F L ∧ z ∈ L ∧
    ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ValueBound t e L.toSubfield}

/-- Intrinsic characterisation by finite extensions with tame value groups. -/
theorem tame_eq_closure_union :
    (tame p t : Set K) =
      closure (tameUnion p t (Subfield.closure ({t} : Set K)).topologicalClosure) := by
  apply Set.Subset.antisymm
  · apply closure_mono (s := (tameRat p t : Set K))
    intro z hz
    obtain ⟨L, hfin, hz', e, he, hp, u, hu, hle⟩ :=
      exists_finite_stage p (norm_pos_iff.mp ht) hz
    exact ⟨L, hfin, hz', e, he, hp, fun x hx => (stage_values p t ht ht' he hu).closure t x (hle hx)⟩
  · refine closure_minimal ?_ (tame_closed p t)
    rintro z ⟨L, -, hz, e, he, hp, hv⟩
    have htL : t ∈ L.toSubfield :=
      IntermediateField.algebraMap_mem L ⟨t, (Subfield.le_topologicalClosure _)
        (Subfield.subset_closure (Set.mem_singleton t))⟩
    exact ramification_le p t ht ht' hd _ htL he hp hv hz

/-- The same criterion holds even allowing arbitrary subfields containing t
with bounded prime-to-p ramification. -/
theorem tame_eq_closure_subfields :
    (tame p t : Set K) = closure {z | ∃ L : Subfield K, t ∈ L ∧ z ∈ L ∧
      ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ValueBound t e L} := by
  apply Set.Subset.antisymm
  · rw [tame_eq_closure_union p t ht ht' hd]
    apply closure_mono
    rintro z ⟨L, -, hz, e, he, hp, hv⟩
    have htL : t ∈ L.toSubfield :=
      IntermediateField.algebraMap_mem L ⟨t, (Subfield.le_topologicalClosure _)
        (Subfield.subset_closure (Set.mem_singleton t))⟩
    exact ⟨L.toSubfield, htL, hz, e, he, hp, hv⟩
  · refine closure_minimal ?_ (tame_closed p t)
    rintro z ⟨L, htL, hz, e, he, hp, hv⟩
    exact ramification_le p t ht ht' hd _ htL he hp hv hz

end

namespace Model
variable (p : ℕ) [Fact p.Prime]

/-- Inside the actual completed algebraic closure of the Laurent series field,
the explicit tame completion is exactly the closure of all finite extensions
of the Laurent series field with prime-to-p ramification index. -/
theorem completedTame_eq_closure_union :
    (completedTame p : Set (K p)) = closure (tameUnion p (t p) (baseMap p).fieldRange) := by
  rw [← tame_eq, ← base_eq]
  exact tame_eq_closure_union p (t p) (t_pos p) (t_lt p) (dense p)

end Model

end ScottishBookTame
