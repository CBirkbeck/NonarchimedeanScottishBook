module
public import LocalPerfectoid.Questions.Q20.SwanApprox
public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic.Ring

/-! # Swan seminormality of a perfectoid Tate ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
local notation "O" => powerBoundedSubring A

omit [CompleteSpace A] [T2Space A] [IsUniformAddGroup A] in
private lemma small [IsUniform A] (e : Aˣ) (h : IsTopologicallyNilpotent (e : A))
    (x : ℕ → A) (hx : ∀ n, IsPowerBounded (x n * ↑(e ^ n)⁻¹)) :
    Tendsto x atTop (𝓝 0) := by
  have ht := IsUniform.isBounded_powerBoundedSubring.tendsto_mul
    (a := fun n : ℕ ↦ (e : A) ^ n) (b := fun n ↦ x n * ↑(e ^ n)⁻¹)
    h (Eventually.of_forall fun n ↦ mem_powerBoundedSubring.mpr (hx n))
  exact ht.congr (fun n ↦ by
    rw [mul_left_comm, ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one])

omit [CompleteSpace A] [T2Space A] [IsUniformAddGroup A] in
private lemma adjacent {e : Aˣ} (h : IsPowerBounded (e : A))
    (x : ℕ → A) (a : A) (hx : ∀ n, IsPowerBounded ((x n - a) * ↑(e ^ (3 * n))⁻¹)) (n : ℕ) :
    IsPowerBounded ((x (n + 1) - x n) * ↑(e ^ (3 * n))⁻¹) := by
  have h₁ := (hx (n + 1)).mul (h.pow 3)
  rw [Nat.mul_add, mul_one, pow_add, mul_inv_rev, Units.val_mul, ← Units.val_pow_eq_pow_val,
    mul_assoc, mul_right_comm (↑(e ^ 3)⁻¹ : A), Units.inv_mul, one_mul] at h₁
  simpa only [← sub_eq_add_neg, ← sub_mul, sub_sub_sub_cancel_right] using h₁.add (hx n).neg

omit [CompleteSpace A] [T2Space A] [IsUniformAddGroup A] in
private lemma root_error {x y : A} (hx : IsPowerBounded x) (hy : IsPowerBounded y) (v : A)
    (hs : IsPowerBounded ((x ^ 2 - y ^ 2) * v ^ 3))
      (hc : IsPowerBounded ((x ^ 3 - y ^ 3) * v ^ 3)) :
    IsPowerBounded ((x - y) * v) := by
  apply IsPowerBounded.of_pow (by decide : 3 ≠ 0)
  rw [show ((x - y) * v) ^ 3 = 4 * ((x ^ 3 - y ^ 3) * v ^ 3) - 3 * (x + y) *
    ((x ^ 2 - y ^ 2) * v ^ 3) by ring]
  apply mem_powerBoundedSubring.mp
  exact (O).sub_mem ((O).mul_mem (by norm_num) (mem_powerBoundedSubring.mpr hc))
    ((O).mul_mem ((O).mul_mem (by norm_num) (mem_powerBoundedSubring.mpr (hx.add hy)))
      (mem_powerBoundedSubring.mpr hs))

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (π : PseudoUniformizerRoots p A)

include π in
theorem integral_ratio (a : O) (b : A) (he : (a : A) ^ 3 = b ^ 2) :
    ∃ z : A, z ^ 2 = a ∧ z ^ 3 = b := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let e := π.unitRoot 0
  have ht : IsTopologicallyNilpotent (e : A) := by
    rw [show (e : A) = _ from π.coe_unitRoot 0]
    exact π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent
  have hb := IsPowerBounded.of_isTopologicallyNilpotent ht
  choose z hz hs hc using fun n ↦ approximate_ratio π a b he (3 * n)
  have hC : CauchySeq z := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    apply small e ht
    intro n
    have h₂ := adjacent hb (fun i ↦ z i ^ 2) (a : A) hs n
    have h₃ := adjacent hb (fun i ↦ z i ^ 3) b hc n
    rw [mul_comm 3 n, pow_mul, ← inv_pow, Units.val_pow_eq_pow_val] at h₂ h₃
    exact root_error (hz _) (hz _) _ h₂ h₃
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hlim (k : ℕ) (y : A) (h : ∀ n : ℕ, IsPowerBounded ((z n ^ k - y) * ↑(e ^ (3 * n))⁻¹)) :
      x ^ k = y := by
    have h₁ := small (e ^ 3) (by rw [Units.val_pow_eq_pow_val]; exact ht.pow (by decide))
      (fun n ↦ z n ^ k - y) (fun n ↦ by rw [← pow_mul]; exact h n)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hx.pow k).sub tendsto_const_nhds) h₁)
  exact ⟨x, hlim 2 _ hs, hlim 3 _ hc⟩

include hp in
/-- Swan's square-cube criterion, including mixed characteristic with p-torsion. -/
theorem perfectoid_swan : SwanSeminormal A := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  intro a b he
  let e := π.unitRoot 0
  have ht : IsTopologicallyNilpotent (e : A) := by
    rw [show (e : A) = _ from π.coe_unitRoot 0]
    exact π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent
  have hh := (ht.pow (by decide : 2 ≠ 0)).mul_const a
  rw [zero_mul] at hh
  obtain ⟨n, hn⟩ := (hh.eventually ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _))).exists
  let d := e ^ n
  have ha : (d : A) ^ 2 * a ∈ O := by
    unfold d; rw [Units.val_pow_eq_pow_val, pow_right_comm]; exact hn
  obtain ⟨z, hz, hz'⟩ := integral_ratio π ⟨_, ha⟩ ((d : A) ^ 3 * b)
    (by change ((d : A) ^ 2 * a) ^ 3 = _; rw [mul_pow, he, mul_pow, pow_right_comm])
  refine ⟨(↑d⁻¹ : A) * z, ?_, ?_⟩
  · rw [mul_pow, hz]; change (↑d⁻¹ : A) ^ 2 * ((d : A) ^ 2 * a) = _
    rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  · rw [mul_pow, hz', ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

end ScottishTwenty.Laurent
end
