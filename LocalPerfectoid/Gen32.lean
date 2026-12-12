module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.Analysis.Normed.Ring.Quotient.Basic
public import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Scalar translates generate the unit ideal

For a nonzero restricted power series over a nontrivially valued field, all translates
by sufficiently small vectors of scalars generate the unit ideal. The result holds
for any positive radius, without restrictions on characteristic or residue field.

The proof works in the Banach quotient by a putative maximal ideal. In this quotient
the shifted series is nonzero by invertibility of translation. To detect a nonzero
coefficient choose positive integer weights with unique minimum on the support and
specialize the variables to powers of a small scalar.
-/

@[expose] public section

noncomputable section

namespace LocalPerfectoid.ScottishBook.Gen32

open MvPowerSeries TauCeti.MvPowerSeries TauCeti.Huber

local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)

variable {n : ℕ}

private def degree (w : Fin n → ℕ) (d : Fin n →₀ ℕ) : ℕ := ∑ i, w i * d i

private theorem nat_min {α : Type*} (S : Set α) (hS : S.Nonempty) (f : α → ℕ) :
    ∃ m ∈ S, ∀ k ∈ S, f m ≤ f k := by
  classical
  have h : ∃ r, ∃ m ∈ S, f m = r := ⟨_, hS.choose, hS.choose_spec, rfl⟩
  obtain ⟨m, hm, e⟩ := Nat.find_spec h
  exact ⟨m, hm, fun k hk => e.le.trans (Nat.find_min' h ⟨k, hk, rfl⟩)⟩

/-- Refine any tie by increasing the weights and adding one to the next coordinate.
All new minimizers are old minimizers agreeing in that coordinate. -/
private theorem separate (S : Set (Fin n →₀ ℕ)) (hS : S.Nonempty) (s : Finset (Fin n)) :
    ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧ ∃ m ∈ S,
      ∀ k ∈ S, degree w m ≤ degree w k ∧
        (degree w k = degree w m → ∀ i ∈ s, k i = m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm, h⟩ := nat_min S hS (degree (fun _ => 1))
    exact ⟨_, fun _ => Nat.one_pos, m, hm, fun k hk => ⟨h k hk, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨w, hw, b, hb, h⟩ := ih
    let T := {k ∈ S | degree w k = degree w b}
    obtain ⟨m, ⟨hm, he⟩, hmin⟩ := nat_min T ⟨b, hb, rfl⟩ fun k => k i
    let v := fun j => (m i + 1) * w j + if j = i then 1 else 0
    have hv (k : Fin n →₀ ℕ) : degree v k = (m i + 1) * degree w k + k i := by
      simp [degree, v, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum, ite_mul]
    refine ⟨v, fun j => Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (hw j)) _, m, hm, ?_⟩
    intro k hk
    rw [hv, hv, he]
    rcases (h k hk).1.eq_or_lt with e | e
    · have hh : m i ≤ k i := hmin k ⟨hk, e.symm⟩
      rw [e]
      refine ⟨by omega, ?_⟩
      intro heq j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · omega
      · exact ((h k hk).2 e.symm j hj).trans ((h m hm).2 he j hj).symm
    · have ht := Nat.mul_le_mul_left (m i + 1) e
      rw [Nat.mul_succ] at ht
      constructor
      · omega
      · intro heq
        omega

private theorem unique_min (S : Set (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧ ∃ m ∈ S,
      ∀ k ∈ S, k ≠ m → degree w m < degree w k := by
  obtain ⟨w, hw, m, hm, h⟩ := separate S hS Finset.univ
  refine ⟨w, hw, m, hm, fun k hk hkm => lt_of_le_of_ne (h k hk).1 ?_⟩
  intro e
  exact hkm (Finsupp.ext fun i => (h k hk).2 e.symm i (Finset.mem_univ _))

variable {K : Type*} [NontriviallyNormedField K]
  {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormedAlgebra K R]
  [CompleteSpace R] [NormOneClass R]

omit [CompleteSpace R] [NormOneClass R] in
private theorem term_norm (f : Disc (Fin n) R) (w : Fin n → ℕ) (t : K)
    (m : Fin n →₀ ℕ) :
    ‖weightedEvalTerm (RingHom.id R) (fun i => algebraMap K R (t ^ w i)) f m‖ =
      ‖t‖ ^ degree w m * ‖coeff m f.val‖ := by
  rw [weightedEvalTerm_def, RingHom.id_apply, mul_comm]
  simp only [← map_pow, ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, degree,
    ← Algebra.smul_def, norm_smul, norm_pow]

/-- Scalar vectors are a uniqueness set on every smaller polydisc, even for
restricted series with coefficients in a Banach algebra. -/
theorem exists_small_eval (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K R]
    (f : Disc (Fin n) R) (hf : f ≠ 0) (E : ℝ) (hE : 0 < E) :
    ∃ a : Fin n → K, ∃ ha : ∀ i, ‖a i‖ ≤ 1, (∀ i, ‖a i‖ ≤ E) ∧
      restrictedEval₂ (c := fun _ => 1) (RingHom.id R) (fun i => algebraMap K R (a i))
        (fun _ => le_rfl) (fun i => (norm_algebraMap' R _).le.trans (ha i)) f ≠ 0 := by
  classical
  have hfn := norm_pos_iff.mpr hf
  let S := {m : Fin n →₀ ℕ | coeff m f.val ≠ 0}
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := exists_norm_coeff_eq_norm f
    exact ⟨k, norm_pos_iff.mp (hk.symm ▸ hfn)⟩
  obtain ⟨w, hw, m, hm, h⟩ := unique_min S hS
  have hc := norm_pos_iff.mpr (show coeff m f.val ≠ 0 from hm)
  obtain ⟨t, ht, hl⟩ := NormedField.exists_norm_lt K
    (lt_min (lt_min one_pos hE) (div_pos hc hfn))
  obtain ⟨hl', hr⟩ := lt_min_iff.mp hl
  obtain ⟨ht1, htE⟩ := lt_min_iff.mp hl'
  let a := fun i => t ^ w i
  have hat (i : Fin n) : ‖a i‖ ≤ ‖t‖ := by
    rw [show a i = t ^ w i from rfl, norm_pow]
    simpa using pow_le_pow_of_le_one ht.le ht1.le (show 1 ≤ w i from hw i)
  have ha (i) : ‖a i‖ ≤ 1 := (hat i).trans ht1.le
  refine ⟨a, ha, fun i => (hat i).trans htE.le, ?_⟩
  let F := weightedEvalTerm (RingHom.id R) (fun i => algebraMap K R (a i)) f.val
  have hF (k) : ‖F k‖ = ‖t‖ ^ degree w k * ‖coeff k f.val‖ := term_norm f w t k
  have hs := hasSum_restrictedEval₂ (c := fun _ => 1) (RingHom.id R)
    (fun i => algebraMap K R (a i)) (fun _ => le_rfl)
    (fun i => (norm_algebraMap' R _).le.trans (ha i)) f
  rw [← hs.tsum_eq, hs.summable.tsum_eq_add_tsum_ite m]
  have hsmall : ‖∑' k, if k = m then 0 else F k‖ ≤ ‖t‖ ^ (degree w m + 1) * ‖f‖ := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
    intro k
    by_cases hk : k = m
    · rw [ite_eq_left hk, norm_zero]
      positivity
    rw [ite_eq_right hk, hF]
    by_cases hz : coeff k f.val = 0
    · rw [hz, norm_zero, mul_zero]
      positivity
    exact mul_le_mul (pow_le_pow_of_le_one ht.le ht1.le (h k hz hk))
      (norm_coeff_le_norm f k) (norm_nonneg _) (by positivity)
  have hlt : ‖t‖ ^ (degree w m + 1) * ‖f‖ < ‖F m‖ := by
    rw [hF, pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hfn).mp hr) (pow_pos ht _)
  intro he
  have e : (∑' k, if k = m then 0 else F k) = -F m := eq_neg_of_add_eq_zero_right he
  rw [e, norm_neg] at hsmall
  exact hlt.not_ge hsmall

variable [IsUltrametricDist K] [CompleteSpace K]

private def var (R : Type*) [NormedCommRing R] [IsUltrametricDist R] (i : Fin n) :
    Disc (Fin n) R := ⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩

omit [CompleteSpace R] [NormOneClass R] [CompleteSpace K] in
private theorem base_var (hφ : ∀ x : K, ‖algebraMap K R x‖ ≤ 1 * ‖x‖) (i : Fin n) :
    restrictedMap (algebraMap K R) hφ (var K i) = var R i := by
  apply Subtype.ext
  rw [coe_restrictedMap]
  exact MvPowerSeries.map_X _ _

/-- The image of a scalar translate can be made nonzero in a Banach algebra. -/
theorem lift_shift [Nontrivial R] (q : Disc (Fin n) K →+* R)
    (hq : ∀ x, ‖q x‖ ≤ ‖x‖) (hc : ∀ x, q (algebraMap K _ x) = algebraMap K R x)
    (f : Disc (Fin n) K) (hf : f ≠ 0) (E : ℝ) (hE : 0 < E) :
    ∃ a : Fin n → K, ∃ ha : ∀ i, ‖a i‖ ≤ 1, (∀ i, ‖a i‖ ≤ E) ∧
      q (restrictedTranslate (r := fun _ => 1) a ha f) ≠ 0 := by
  let x (i : Fin n) := q (var K i)
  have hx (i) : ‖x i‖ ≤ 1 := (hq _).trans (norm_X i).le
  have hφ : ∀ z : K, ‖algebraMap K R z‖ ≤ 1 * ‖z‖ := by
    intro z
    rw [one_mul, norm_algebraMap']
  let B : Disc (Fin n) K →+* Disc (Fin n) R := restrictedMap (algebraMap K R) hφ
  let T := restrictedTranslate (r := fun _ => 1) x hx
  have hB : Function.Injective B := restrictedMap_injective _ hφ (algebraMap K R).injective
  have hT : Function.Injective T := by
    rw [show ⇑T = ⇑(restrictedTranslateEquiv x hx) from (coe_restrictedTranslateEquiv _ _).symm]
    exact (restrictedTranslateEquiv x hx).injective
  have hne : T (B f) ≠ 0 := by
    rw [← map_zero T, ← map_zero B]
    exact hT.ne (hB.ne hf)
  obtain ⟨a, ha, haE, h⟩ := exists_small_eval K _ hne E hE
  refine ⟨a, ha, haE, ?_⟩
  let y (i : Fin n) := algebraMap K R (a i)
  have hy (i) : ‖y i‖ ≤ 1 := (norm_algebraMap' R _).le.trans (ha i)
  let e := restrictedEval₂ (c := fun _ => 1) (RingHom.id R) y (fun _ => le_rfl) hy
  let z := x + y
  have hz (i) : ‖z i‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hx i) (hy i))
  let ψ := restrictedEval₂ (c := fun _ => 1) (algebraMap K R) z
    (fun u => (norm_algebraMap' R u).le) hz
  have heq : (e.comp T.toRingHom).comp B = ψ := by
    apply eq_restrictedEval₂
    · exact ((continuous_restrictedEval₂ _ _ _ _).comp (continuous_restrictedTranslate _ _)).comp
        (continuous_restrictedMap _ _)
    · intro u
      simp [e, T, B]
    · intro i
      change e (T (B (var K i))) = x i + y i
      rw [show B (var K i) = var R i from base_var hφ i]
      simp [T, e, var, add_comm]
  have heq' : q.comp (restrictedTranslate (r := fun _ => 1) a ha).toRingHom = ψ := by
    apply eq_restrictedEval₂
    · exact (AddMonoidHomClass.continuous_of_bound q 1 (by simpa using hq)).comp
        (continuous_restrictedTranslate _ _)
    · intro u
      simp [hc]
    · intro i
      simp [z, x, y, var, hc]
  exact (DFunLike.congr_fun (heq.trans heq'.symm) f) ▸
    (show (e.comp T.toRingHom).comp B f ≠ 0 from h)

/-- The translates on an arbitrarily small scalar polydisc generate the
unit ideal. A proper ideal would lie in a maximal ideal, whose quotient is a Banach
algebra contradicting the existence of a nonzero translated image. -/
theorem span_translate (f : Disc (Fin n) K) (hf : f ≠ 0) (E : ℝ) (hE : 0 < E) :
    Ideal.span {g : Disc (Fin n) K | ∃ a : Fin n → K, ∃ ha : ∀ i, ‖a i‖ ≤ 1,
      (∀ i, ‖a i‖ ≤ E) ∧ g = restrictedTranslate (r := fun _ => 1) a ha f} = ⊤ := by
  by_contra hp
  obtain ⟨I, hI, h⟩ := Ideal.exists_le_maximal _ hp
  obtain ⟨a, ha, haE, he⟩ :=
    lift_shift (K := K) (n := n) (R := (Disc (Fin n) K) ⧸ I) (Ideal.Quotient.mk I)
      (Ideal.Quotient.norm_mk_le_norm I) (fun _ => rfl) f hf E hE
  exact he (Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.subset_span ⟨a, ha, haE, rfl⟩)))

end LocalPerfectoid.ScottishBook.Gen32
