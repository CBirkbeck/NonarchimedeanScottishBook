module

public import LocalPerfectoid.Questions.Q15.Obstruction
public import LocalPerfectoid.Questions.Q15.Regular
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Tactic.Ring

/-! # The second Witt digit of a simultaneous multiple -/

@[expose] public section
namespace ScottishFifteen.Obstruction
open WittVector Finset

variable {p : ℕ} [Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (D : Obstruction p V)
local notation "R" => WittVector p V
local notation "ξ" => fun i : ℕ ↦ teichmuller p (D.a i) - (p : R)

omit [IsDomain V] [CharP V p] [PerfectRing V p] in
private lemma digit_teich (v : V) : constantCoeff (teichmuller p v) = v :=
  teichmuller_coeff_zero p _

omit [IsDomain V] [PerfectRing V p] in
lemma digit_factor (i : ℕ) : constantCoeff (ξ i) = D.a i := by
  rw [map_sub, digit_teich, map_natCast, CharP.cast_eq_zero, sub_zero]

omit [IsDomain V] in
private lemma decompose (x : R) : ∃ y : R, x = teichmuller p (constantCoeff x) + p * y := by
  have h : (p : R) ∣ x - teichmuller p (constantCoeff x) := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub,
      digit_teich, sub_self]
  obtain ⟨y, hy⟩ := h
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩

omit [PerfectRing V p] in
/-- Remove the last linear factor and compute its correction to the
second digit before continuing with the shorter product. -/
private lemma second_digit (n : ℕ) (x U y : R)
    (hU : U = teichmuller p (constantCoeff U) + p * y)
    (h : teichmuller p D.c + p * x = (∏ i ∈ range n, ξ i) * U) :
    constantCoeff x + ∑ i ∈ range n, D.u i =
      (∏ i ∈ range n, D.a i) * constantCoeff y := by
  induction n generalizing U y with
  | zero =>
    rw [range_zero, prod_empty, one_mul] at h
    have hu : D.c = constantCoeff U := by
      simpa only [map_add, map_mul, digit_teich, map_natCast, CharP.cast_eq_zero, zero_mul,
        add_zero] using congrArg constantCoeff h
    rw [hu] at h
    have hxy := mul_left_cancel₀ (WittVector.p_ne_zero p V) (add_left_cancel (h.trans hU))
    simp [hxy]
  | succ n ih =>
    let Z := ξ n * U
    let z := teichmuller p (D.a n) * y - U
    have hz : Z = teichmuller p (constantCoeff Z) + p * z := by
      unfold Z z
      rw [map_mul, digit_factor, map_mul]
      change (teichmuller p (D.a n) - p) * U = _
      rw [sub_mul, show teichmuller p (D.a n) * U =
        teichmuller p (D.a n) * (teichmuller p (constantCoeff U) + p * y) from
          congrArg (fun a ↦ teichmuller p (D.a n) * a) hU]
      ring
    rw [prod_range_succ, mul_assoc] at h
    have hu : D.c = (∏ i ∈ range n, D.a i) * (D.a n * constantCoeff U) := by
      simpa only [map_add, map_mul, digit_teich, map_natCast, CharP.cast_eq_zero, zero_mul,
        add_zero, map_prod, digit_factor] using congrArg constantCoeff h
    have hn : D.u n = (∏ i ∈ range n, D.a i) * constantCoeff U := by
      apply mul_left_cancel₀ (D.a_ne n)
      rw [D.ub, hu, mul_left_comm]
    have hh := ih Z z hz h
    unfold z at hh
    rw [map_sub, map_mul, digit_teich] at hh
    rw [sum_range_succ, ← add_assoc, hh, hn, prod_range_succ]
    ring

theorem no_multiple (H : R) (hc : constantCoeff H = D.c)
    (hd : ∀ n : ℕ, (∏ i ∈ range n, ξ i) ∣ H) : False := by
  obtain ⟨x, hx⟩ := decompose H
  rw [hc] at hx
  apply D.empty
  refine ⟨constantCoeff x, fun n ↦ ?_⟩
  obtain ⟨U, hU⟩ := hd n
  obtain ⟨y, hy⟩ := decompose U
  exact ⟨constantCoeff y, second_digit D n x U y hy (hx.symm.trans hU)⟩

end ScottishFifteen.Obstruction
