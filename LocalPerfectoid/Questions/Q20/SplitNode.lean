module
public import LocalPerfectoid.Questions.Q20.Node
import Mathlib.Tactic.Ring

/-! # Splitting the iterated projection, with a telescoping integral bound -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Node
open ScottishTwenty.Fourier Finset
open Algebra (trace)

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    {cut : ℕ} {D : Data p S} {N : Node D R cut} {B : Type*} [CommRing B] [Algebra S B]
    {ρ : R →+* B} (hρ : ∀ a, ρ (algebraMap S R a) = algebraMap S B a)
    {φ : PadicAlgCl p →+* B} {Z : Roots p (PadicAlgCl p)} {W : B} {n : ℕ} {prim : Prop}

local notation "η" => algebraMap S B

def Weight (D : Data p S) (cut : ℕ) (n : ℕ) (x : B) : Prop :=
  ∃ a : B, IsIntegral S a ∧ η (D.t (cut + 1)) * x = η (D.t (cut + 1 + n)) * a

def Split (Z : Roots p (PadicAlgCl p)) (N : Node D R cut) (n : ℕ) (prim : Prop)
    (ρ : R →+* B) (φ : PadicAlgCl p →+* B) (W : B) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (f : δ → N.A →+* B) (k : δ → ℕ) (w : δ → B),
  (∀ i r, f i (N.g r) = ρ r) ∧ (∀ i, prim → 0 < n ∧ ¬p ∣ k i) ∧
  (∀ i, f i N.x = φ (Z.root n) ^ (k i) * W) ∧
  (∀ i, Weight D cut n (w i)) ∧ (∑ i, w i) = 1 ∧
  ∀ a, ρ (N.proj a) = ∑ i, w i * f i a

omit hp in
include hρ in
lemma integral_value (f : N.A →+* B) (hf : ∀ r, f (N.g r) = ρ r) (a : N.L) :
    IsIntegral S (f (N.ψ a)) := by
  have he : (f.comp N.ψ).comp N.i = η := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, N.square, hf, hρ]
  have ht := (N.integral a).map (f.comp N.ψ)
  rw [he] at ht
  exact ht

include hρ in
lemma integral_weight (f : N.Y →+* B) (hf : ∀ r, f (N.base (N.g r)) = ρ r) (n : ℕ) :
    IsIntegral S (η (D.t (cut + 1 + n + 1)) * f (N.weight n)) := by
  have h := integral_value (N := N.next n) hρ f hf ⟨_, N.weight_mem n⟩
  change IsIntegral S (f (N.lift (N.i (D.t (cut + 1 + n + 1))) * N.weight n)) at h
  rw [map_mul, RingHom.comp_apply, N.square, hf, hρ] at h
  exact h

lemma Weight.step {x y : B} (hx : Weight D cut n x)
    (hy : IsIntegral S (η (D.t (cut + 1 + n + 1)) * y)) :
    Weight D cut (n + 1) (x * y) := by
  obtain ⟨a, ha, he⟩ := hx
  let t := η (D.t (cut + 1 + n + 1))
  have ht : IsIntegral S t := isIntegral_algebraMap
  have hf : η (D.t (cut + 1 + n)) = t ^ (p - 2) * t * t := by
    rw [← pow_succ, ← pow_succ, show p - 2 + 1 + 1 = p by have := hp.out.two_le; omega,
      show t = _ from rfl, ← map_pow, D.roots]
  refine ⟨t ^ (p - 2) * a * (t * y), ((ht.pow _).mul ha).mul hy, ?_⟩
  rw [← mul_assoc, he, hf]
  change _ = t * _
  ring

omit hp in
lemma Weight.bound {x : B} (hx : Weight D cut n x) : IsIntegral S (η (D.t (cut + 1)) * x) := by
  obtain ⟨a, ha, he⟩ := hx
  rw [he]
  exact isIntegral_algebraMap.mul ha

lemma root_power (Z : Roots p (PadicAlgCl p)) (n : ℕ) :
    Z.root (n + 1) ^ (p ^ n) = Z.root 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' p n, pow_mul, Z.compat, ih]

lemma primitive (Z : Roots p (PadicAlgCl p)) : IsPrimitiveRoot (Z.root 1) p := by
  simpa using Z.prim 1

include hρ in
lemma Split.step (h : Split Z N n prim ρ φ (W ^ p)) :
    Split Z (N.next n) (n + 1) prim ρ φ W := by
  obtain ⟨δ, _, f, k, w, hf, hk, hx, hw, hs, hP⟩ := h
  let z (i : δ) := φ (Z.root (n + 1)) ^ (k i) * W
  have hz (i : δ) : z i ^ p = f i (N.ψ N.z.val) := by
    change _ = f i N.x
    rw [hx, show z i = _ from rfl, mul_pow, ← pow_mul, mul_comm (k i), pow_mul, ← map_pow, Z.compat]
  let e (i : δ) := Data.split φ (primitive Z) N.ψ N.z (f i) (z i) (hz i)
  have hbase (i : δ) (j : Fin p) (r : R) : e i j (N.base (N.g r)) = ρ r :=
    (Data.ev_base _ _ _ _ _ _).trans (hf _ _)
  have he (i : δ) (a : N.Y) :
      ∑ j : Fin p, e i j a = f i (trace N.A N.Y a) :=
    (Data.split_trace φ (primitive Z) N.ψ N.z (f i) (z i) (hz i) a).symm
  refine ⟨δ × Fin p, inferInstance, fun t ↦ e t.1 t.2, fun t ↦ t.2.val * p ^ n + k t.1,
      fun t ↦ w t.1 * e t.1 t.2 (N.weight n), fun t ↦ hbase t.1 t.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hn, hk'⟩ := hk t.1 ht
    exact ⟨Nat.succ_pos _, (Nat.dvd_add_right
      (dvd_mul_of_dvd_right (dvd_pow_self p hn.ne') _)).not.mpr hk'⟩
  · intro t
    change e _ _ N.y = _
    have hh : e t.1 t.2 N.y = φ (Z.root 1) ^ t.2.val * z t.1 := Data.ev_gen _ _ _ _ _
    rw [hh, pow_add, pow_mul, ← pow_mul (φ (Z.root (n + 1))) t.2.val,
      mul_comm t.2.val, pow_mul, ← map_pow φ (Z.root (n + 1)), root_power, mul_assoc]
  · exact fun t ↦ (hw t.1).step (integral_weight hρ (e t.1 t.2) (hbase t.1 t.2) n)
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, he, N.trace_weight, map_one, mul_one, hs]
  · intro a
    change ρ (N.proj (trace N.A N.Y (N.weight n * (show N.Y from a)))) = _
    rw [hP, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [← he, mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]; rfl

end ScottishTwenty.Kummer.Node
end
