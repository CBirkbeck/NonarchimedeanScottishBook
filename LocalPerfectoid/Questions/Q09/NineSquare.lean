module

public import LocalPerfectoid.Questions.Q09.NineLift
public import LocalPerfectoid.Questions.Q09.NineNegative
public import LocalPerfectoid.Questions.Q09.NineNagata
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-! # The square-zero source and the obstruction after scalar extension -/
namespace ScottishNine

open TrivSqZeroExt

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
  [Module Rᵐᵒᵖ N] [IsCentralScalar R N]

private def project : TrivSqZeroExt R N →+* R where
  toFun := fst
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_one' := rfl
  map_mul' := fun _ _ => rfl

omit [IsCentralScalar R N] in
private theorem mul_nil (a : TrivSqZeroExt R N) (n : N) :
    a * inr n = inr (a.fst • n) := by
  apply TrivSqZeroExt.ext <;> simp [fst_mul, snd_mul]

omit [IsCentralScalar R N] in
private theorem kernel_quotients
    (hdiv : ∀ a : R, ∀ m : N, ∃ k : ℕ, ∃ n : N, a^k • (a • n - m) = 0)
    (s a : TrivSqZeroExt R N) (hf : project a = 0) :
    ∃ k : ℕ, ∃ b : TrivSqZeroExt R N, s^k * (s * b - a) = 0 := by
  obtain ⟨k,n,hn⟩ := hdiv s.fst a.snd
  refine ⟨k,inr n, ?_⟩
  have ha : a = inr a.snd := TrivSqZeroExt.ext hf rfl
  rw [mul_nil, ha, ← inr_sub, mul_nil, fst_pow, hn, inr_zero]

private theorem domain_bound (k : Type) [Field k] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] (π : R) (hp : π ≠ 0) (T : Finset R) (s : R) : Bound π T s := by
  by_cases hs : s = 0
  · have he : (1 : Localization.Away s) = 0 := by
      have h := IsLocalization.Away.mul_invSelf (S := Localization.Away s) s
      rw [hs] at *
      simpa using h.symm
    have : Subsingleton (Localization.Away s) := subsingleton_of_zero_eq_one he.symm
    exact ⟨0, fun z _ => (Subsingleton.elim (0 : Localization.Away s) _ :
      (0 : Localization.Away s) = (algebraMap R _ π)^0*z) ▸ (chart T s).zero_mem⟩
  · exact nagata_bound k π s hp hs (chart T s)
      (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)

/-- All the charts of the polynomial square-zero source are uniform. -/
theorem positive_bound (k : Type) [Field k] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] (π : R) (hp : π ≠ 0)
    (hdiv : ∀ a : R, ∀ m : N, ∃ j : ℕ, ∃ n : N, a^j • (a • n - m) = 0)
    (T : Finset (TrivSqZeroExt R N)) (s : TrivSqZeroExt R N) : Bound (inl π) T s := by
  refine bound_of_quotient (project (R := R) (N := N)) (fun a => ⟨inl a,rfl⟩)
    (kernel_quotients hdiv) (inl π) T s ?_
  intro T'
  change Bound π T' s.fst
  exact domain_bound k π hp T' s.fst

omit [IsCentralScalar R N] [Module Rᵐᵒᵖ N] in
/-- Cancellation by x works modulo every power of the parameter. -/
private theorem cancel_pow (π x : R)
    (hi : ∀ (d : ℕ) (m n : N), x • m = π ^ d • n → ∃ u : N, m = π ^ d • u)
    (d l : ℕ) (m n : N) (h : x ^ l • m = π ^ d • n) : ∃ u : N, m = π ^ d • u := by
  induction l generalizing n with
  | zero => exact ⟨n,by simpa using h⟩
  | succ l ih =>
    rw [pow_succ',mul_smul] at h
    obtain ⟨u,hu⟩ := hi d _ _ h
    exact ih u hu

private theorem snd_mul_left (a : TrivSqZeroExt R N) (x : R) :
    (a * inl x).snd = x • a.snd := by
  rw [snd_mul,snd_inl,fst_inl,smul_zero,zero_add,op_smul_eq_smul]

/-- The image of a single denominator detects failure on the target. -/
theorem negative_bound {B : Type} [CommRing B] (φ : B →+* TrivSqZeroExt R N)
    (t s : B) (π x : R) (ht : φ t = inl π) (hs : φ s = inl x)
    (hnil : ∀ m : N, ∃ w : B, w*w = 0 ∧ φ w = inr m)
    (hi : ∀ (d : ℕ) (m n : N), x • m = π ^ d • n → ∃ u : N, m = π ^ d • u)
    (hm : ∀ d : ℕ, ∃ m : N, ∀ n u : N, π^d • m ≠ x • n + π^(d+1) • u) :
    ¬ Bound t {t} s := by
  intro h
  obtain ⟨d,hd⟩ := forced_congruence h
  obtain ⟨m,hmiss⟩ := hm d
  obtain ⟨w,hw,hφ⟩ := hnil m
  obtain ⟨l,a,b,he⟩ := hd w hw
  have he' := congrArg (fun y => (φ y).snd) he
  simp only [map_add, map_mul, map_pow, ht, hs, hφ, inl_pow, snd_add, snd_mul_left,
    mul_nil, fst_inl, snd_inr] at he'
  have he'' : x^l • (π^d • m - x • (φ a).snd) = π^(d+1) • (φ b).snd := by
    rw [smul_sub, ← mul_smul (x^l) x, ← pow_succ, ← he', add_sub_cancel_left]
  obtain ⟨u,hu⟩ := cancel_pow π x hi _ _ _ _ he''
  exact hmiss _ u (sub_eq_iff_eq_add'.mp hu)

end ScottishNine
