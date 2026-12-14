module
public import LocalPerfectoid.Questions.Q05.FiveBasic
public import LocalPerfectoid.Shared.NineBound
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ScottishFive
open TauCeti.Localization ScottishNine Polynomial
open scoped TensorProduct
noncomputable section

section Obstruction

variable {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]

open Classical in
/-- The integral model adjoining w/p. -/
def pChart (p : ℕ) (w : R) := chart {w, (p : R)} (p : R)

private lemma chart_decompose (p : ℕ) (w : R) (x : pChart p w) :
    ∃ (a : R) (b : Localization.Away (p : R)), (x : Localization.Away (p : R)) =
      algebraMap R _ a + algebraMap R _ w * b := by
  classical
  obtain ⟨v, hv⟩ := x
  change ∃ (a : R) (b : Localization.Away (p : R)), v =
      algebraMap R _ a + algebraMap R _ w * b
  unfold pChart chart at hv
  induction hv using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi : (i : R) = w ∨ (i : R) = p := by simpa using i.property
    dsimp only
    rcases hi with hw | hp
    · refine ⟨0, IsLocalization.Away.invSelf (p:R), ?_⟩
      rw [hw, map_zero, zero_add, mul_comm, invSelf_mul_algebraMap]
    · exact ⟨1, 0, by rw [hp, divBy_self, map_one, mul_zero, add_zero]⟩
  | algebraMap a => exact ⟨a, 0, by rw [mul_zero, add_zero]⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a, b, rfl⟩ := h₁
    obtain ⟨c, d, rfl⟩ := h₂
    exact ⟨a+c, b+d, by rw [map_add]; ring⟩
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a, b, rfl⟩ := h₁
    obtain ⟨c, d, rfl⟩ := h₂
    refine ⟨a*c, algebraMap R _ a * d + b * (algebraMap R _ c + algebraMap R _ w * d), ?_⟩
    rw [map_mul]
    ring

private lemma chart_obstruction (p : ℕ) (hp : (p : K) ≠ 0) (hn : ¬IsUnit (p : K))
    (w z : R) (L : R →+ K) (hz : L z = 1) (hw : ∀ x : R, L (w*x) = 0)
    (M : ℕ) : ¬ (p : pChart p w)^(M+1) ∣ (p : pChart p w)^M *
      algebraMap R (pChart p w) z := by
  rintro ⟨y, hy⟩
  let ι := algebraMap R (Localization.Away (p : R))
  have hy' : ι ((p:R)^M*z) = ι ((p:R)^(M+1)) * y.val := by
    rw [map_mul, map_pow, map_pow]
    rw [map_natCast]
    simpa only [map_pow, map_mul, map_natCast, Subalgebra.val_apply, Subalgebra.coe_algebraMap, ι] using congrArg (pChart p w).val hy
  obtain ⟨a, b, h⟩ := chart_decompose p w y
  change y.val = ι a + ι w * b at h
  rw [h] at hy'
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (p:R) b
  have hm : ι ((p:R)^M*z*p^n) = ι ((p:R)^(M+1)*(a*p^n + w*c)) := by
    rw [map_mul, hy', map_mul, map_add, map_mul, map_mul, map_pow, ι.map_pow, ← hc]
    dsimp [ι]
    ring
  obtain ⟨⟨_, ⟨m, rfl⟩⟩, hmul⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (p:R)) _).mp hm
  have hL (n : ℕ) (x : R) : L ((p:R)^n*x) = (p:K)^n * L x := by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  have he := congrArg L hmul
  change L ((p:R)^m * (_ * _ * _)) = L ((p:R)^m * (_ * (_ + _))) at he
  rw [mul_comm (_ * z), hL, hL, hL, hz, mul_one, hL, hL, map_add, hw, add_zero,
    mul_comm a, hL, pow_succ] at he
  apply hn
  refine IsUnit.of_mul_eq_one (L a) ?_
  apply mul_left_cancel₀ (show (p:K)^m * (p:K)^n * (p:K)^M ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)) (pow_ne_zero _ hp))
  linear_combination -he

private lemma bounded_of_square (p k : ℕ) (x b : R)
    (hx : x^2 = ((p:R)*b)^k*x) : BoundedPowers p k x := by
  refine ⟨k, ?_⟩
  intro m
  cases m with
  | zero => simp
  | succ m =>
    have he : x^(m+1) = ((p:R)*b)^(k*m) * x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ _ (m+1), ih, mul_assoc, ← pow_two, hx, Nat.mul_succ, pow_add, mul_assoc]
    refine ⟨b^(k*m) * x, ?_⟩
    rw [he, mul_pow, Nat.mul_succ, pow_add]
    ring

private lemma obstruction (p : ℕ) (hp : (p : K) ≠ 0) (hn : ¬IsUnit (p : K))
    (w : R) (h : ∀ i : ℕ, ∃ (b z : R) (L : R →+ K), L z = 1 ∧ (∀ x, L (w*x) = 0) ∧
      z^2 = b^(i+1)*z ∧ ∃ c a, b = w*c + (p:R)*a) : ¬Controlled p (pChart p w) := by
  rintro ⟨i, hi⟩
  obtain ⟨b, z, L, hz, hw, hsq, c, a, hb⟩ := h i
  let ι := algebraMap R (pChart p w)
  have hu : (divBy w (p:R) : Localization.Away (p:R)) ∈ pChart p w := by
    classical
    apply Algebra.subset_adjoin
    exact ⟨⟨w, by simp⟩, rfl⟩
  let u : pChart p w := ⟨_, hu⟩
  have hu' : ι w = (p : pChart p w) * u := by
    apply Subtype.ext
    change (algebraMap R (Localization.Away (p:R))) w =
      (pChart p w).val ((p : pChart p w) * u)
    rw [map_mul, map_natCast, ← map_natCast (algebraMap R (Localization.Away (p:R)))]
    exact (algebraMap_mul_divBy _ _).symm
  have hb' : ι b = (p : pChart p w) * (u * ι c + ι a) := by
    rw [hb, map_add, map_mul, map_mul, map_natCast, hu', mul_add, mul_assoc]
  have he := congrArg ι hsq
  rw [map_pow, map_mul, map_pow, hb'] at he
  exact chart_obstruction p hp hn w z L hz hw i (hi _ _ (bounded_of_square _ _ _ _ he))

end Obstruction

section

variable (F : ℕ → ℤ[X])

/-- The polynomial model before p-adic completion, with increasing vanishing orders. -/
abbrev BranchBase := branches (RingHom.id ℤ[X]) (fun i => F i ^ (i+1))

/-- The diagonal embedding in the integral polynomial model. -/
def diagPoly : ℤ[X] →+* BranchBase F where
  toFun f := ⟨(f, fun _ => f), by constructor <;> simp⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def polySpike (i : ℕ) : BranchBase F :=
  ⟨(0, fun j => if j = i then F i ^ (i+1) else 0), by
    constructor
    · intro j
      by_cases h : j = i <;> simp [h]
    · refine (Set.finite_singleton i).subset fun j hj ↦ ?_
      by_contra hn
      exact hj (by simp [show j ≠ i from hn])⟩

private lemma polySpike_square (i : ℕ) :
    polySpike F i ^ 2 = diagPoly F (F i) ^ (i+1) * polySpike F i := by
  rw [← map_pow, pow_two]
  apply Subtype.ext
  apply Prod.ext
  · change (0:ℤ[X]) * 0 = _ * 0
    simp
  · funext j
    by_cases h : j = i <;> simp [polySpike, diagPoly, h]

private def coeffBranch (i : ℕ) (hi : F i ≠ 0) : BranchBase F →+ ℤ[X] where
  toFun x := (x.property.1 i).choose
  map_zero' := by
    apply mul_left_cancel₀ (pow_ne_zero (i+1) hi)
    rw [← ((0:BranchBase F).property.1 i).choose_spec, mul_zero]
    exact sub_self _
  map_add' x y := by
    apply mul_left_cancel₀ (pow_ne_zero (i+1) hi)
    rw [mul_add, ← (x.property.1 i).choose_spec, ← (y.property.1 i).choose_spec,
      ← ((x+y).property.1 i).choose_spec]
    exact add_sub_add_comm _ _ _ _

private lemma coeffBranch_spec (i : ℕ) (hi : F i ≠ 0) (x : BranchBase F) :
    x.val.2 i - x.val.1 = F i ^ (i+1) * coeffBranch F i hi x :=
  (x.property.1 i).choose_spec

private lemma coeffBranch_polySpike (i : ℕ) (hi : F i ≠ 0) :
    coeffBranch F i hi (polySpike F i) = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero (i+1) hi)
  rw [← coeffBranch_spec, mul_one]
  simp [polySpike]

private lemma coeffBranch_diag (i : ℕ) (hi : F i ≠ 0) (a : ℤ[X]) (x : BranchBase F) :
    coeffBranch F i hi (diagPoly F a * x) = a * coeffBranch F i hi x := by
  apply mul_left_cancel₀ (pow_ne_zero (i+1) hi)
  rw [← coeffBranch_spec, mul_left_comm, ← coeffBranch_spec]
  exact (mul_sub a (x.val.2 i) (x.val.1)).symm
end

section Tensor
variable (F : ℕ → ℤ[X]) {S K : Type*} [CommRing S] [CommRing K]

/-- The numerator T − t of the single bad chart. -/
def badNumerator (t : S) : S ⊗[ℤ] BranchBase F :=
  (1:S) ⊗ₜ[ℤ] diagPoly F X - t ⊗ₜ[ℤ] 1

private def detect (i : ℕ) (hi : F i ≠ 0) (t : S) (r : S →+* K) :
    S ⊗[ℤ] BranchBase F →+ K :=
  ((LinearMap.mul' ℤ K).comp (TensorProduct.map r.toIntAlgHom.toLinearMap
    ((aeval (r t)).toLinearMap.comp (coeffBranch F i hi).toIntLinearMap))).toAddMonoidHom

private lemma detect_tmul (i : ℕ) (hi : F i ≠ 0) (t : S) (r : S →+* K)
    (s : S) (x : BranchBase F) :
    detect F i hi t r (s ⊗ₜ[ℤ] x) = r s * aeval (r t) (coeffBranch F i hi x) := by
  simp only [detect, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  rfl

private lemma detect_mul (i : ℕ) (hi : F i ≠ 0) (t : S) (r : S →+* K)
    (x : S ⊗[ℤ] BranchBase F) : detect F i hi t r (badNumerator F t * x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | tmul s b =>
    rw [badNumerator, sub_mul, map_sub, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, detect_tmul, detect_tmul,
      coeffBranch_diag, map_mul, aeval_X, map_mul]
    ring

/-- A single rational chart with denominator p in the scalar-extended model. -/
abbrev negativeChart (p : ℕ) (t : S) := pChart p (badNumerator F t)

theorem five_negative (p : ℕ) [IsDomain K] (hp : (p:K) ≠ 0) (hn : ¬IsUnit (p:K))
    (hf : ∀ i, F i ≠ 0) (t : S) (e : ℕ → S) (he : ∀ i, IsIdempotentElem (e i))
    (hev : ∀ i, (p:S) ∣ e i * aeval t (F i)) (r : ℕ → S →+* K)
    (her : ∀ i, r i (e i) = 1) : ¬Controlled p (negativeChart F p t) := by
  apply obstruction p hp hn
  intro i
  refine ⟨e i ⊗ₜ[ℤ] diagPoly F (F i), e i ⊗ₜ[ℤ] polySpike F i, detect F i (hf i) t (r i),
    ?_, detect_mul F i (hf i) t (r i), ?_, ?_⟩
  · rw [detect_tmul, coeffBranch_polySpike, her, map_one, mul_one]
  · rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      IsIdempotentElem.pow_succ_eq 1 (he i), IsIdempotentElem.pow_succ_eq i (he i),
      Algebra.TensorProduct.tmul_mul_tmul, (he i).eq, polySpike_square]
  · let T := S ⊗[ℤ] BranchBase F
    let ι : S →ₐ[ℤ] T := Algebra.TensorProduct.includeLeft
    let κ : ℤ[X] →ₐ[ℤ] T :=
      Algebra.TensorProduct.includeRight.comp (diagPoly F).toIntAlgHom
    have hd := Polynomial.sub_dvd_eval_sub (κ X) (ι t) ((F i).map (algebraMap ℤ T))
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algHom_apply, aeval_algHom_apply,
      aeval_X_left_apply] at hd
    obtain ⟨c, hc⟩ := hd
    obtain ⟨a, ha⟩ := hev i
    refine ⟨ι (e i) * c, ι a, ?_⟩
    have hb : e i ⊗ₜ[ℤ] diagPoly F (F i) = ι (e i) * κ (F i) := by
      change _ = (e i ⊗ₜ[ℤ] 1) * ((1:S) ⊗ₜ[ℤ] diagPoly F (F i))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hb]
    change ι (e i) * κ (F i) = (κ X - ι t) * _ + (p:T) * ι a
    rw [← map_natCast ι, ← map_mul, ← ha, map_mul, mul_left_comm (κ X - ι t), ← hc]
    ring
end Tensor

end
end ScottishFive
