module
public import LocalPerfectoid.Questions.Q20.Twists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The first-order congruence on a weighted Kummer component -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Finset
open scoped Classical

variable {B S : Type*} [CommRing B] [CommRing S] [Algebra S B]
    {p : ℕ} [hpr : Fact p.Prime] (D : Kummer.Data p S)
    (hp : IsUnit (p : B)) {ξ : PadicAlgCl p} {x y : B}
local notation "η" => algebraMap S B

def Multiple (S : Type*) [CommRing S] [Algebra S B] (a x : B) : Prop :=
  ∃ y : B, IsIntegral S y ∧ x = a * y

variable {b : B}

theorem Multiple.add (hx : Multiple S b x) (hy : Multiple S b y) : Multiple S b (x + y) := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨z + w, hz.add hw, (mul_add ..).symm⟩

theorem Multiple.mul (hx : Multiple S b x) (hy : IsIntegral S y) : Multiple S b (x * y) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z * y, hz.mul hy, mul_assoc ..⟩

theorem Multiple.sum {ι : Type*} (T : Finset ι) (f : ι → B)
    (h : ∀ i ∈ T, Multiple S b (f i)) : Multiple S b (∑ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp⟩
  | @insert i T hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

include hp
theorem unit_root (i : ℕ) : IsUnit (η (D.t i)) := by
  apply isUnit_of_dvd_unit _ hp
  rw [← map_natCast η]
  exact map_dvd η ((dvd_pow_self _ (pow_ne_zero _ hpr.out.ne_zero)).trans (D.t_dvd _))

theorem multiple_root (hx : Multiple S (p : B) (x ^ p)) :
    Multiple S (η (D.t 1)) x := by
  obtain ⟨y, hy⟩ := (unit_root D hp 1).dvd (a := x)
  obtain ⟨z, hz, he⟩ := hx
  refine ⟨y, IsIntegral.of_pow hpr.out.pos ?_, hy⟩
  have hc : (p : B) = η D.e.val * (η (D.t 1)) ^ p := by
    rw [← map_natCast η, D.base, ← map_pow, D.roots, map_mul]
  rw [hy, mul_pow, hc, mul_comm (η D.e.val), mul_assoc] at he
  rw [((unit_root D hp _).pow _).mul_left_cancel he]
  exact (isIntegral_algebraMap).mul hz

theorem root_near (u z : S) (hx : x ^ p = 1 + η (D.t 1) * η (u ^ p + p * z)) :
    Multiple S (η (D.t 1)) (x - 1 - η (D.t 2) * η u) := by
  let I := integralClosure S B
  let τ := algebraMap S I
  have hi : IsIntegral S x := IsIntegral.of_pow hpr.out.pos
    (hx.symm ▸ (isIntegral_one.add (isIntegral_algebraMap.mul isIntegral_algebraMap)))
  let X : I := ⟨x, hi⟩
  have hX : X ^ p = 1 + τ (D.t 1) * τ (u ^ p + p * z) := by
    ext
    exact hx
  have he : (p : I) ∣ (X - (1 + τ (D.t 2) * τ u)) ^ p := by
    have hc := hpr.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all X (1 + τ (D.t 2) * τ u)) 1
    rw [pow_one] at hc
    apply hc.mpr
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hpr.out (1 : I) (τ (D.t 2) * τ u)
    rw [hX, hr, one_pow, mul_pow, ← map_pow τ (D.t 2), D.roots, map_add, map_mul, map_natCast,
      map_pow]
    exact ⟨τ (D.t 1) * τ z - τ (D.t 2) * τ u * r, by ring⟩
  obtain ⟨r, hr⟩ := he
  apply multiple_root D hp
  exact ⟨r, r.property, by rw [sub_sub]; exact congrArg Subtype.val hr⟩

variable (E : Subfield (PadicAlgCl p)) (i : ℤ_[p] →+* E)
    (hi : ∀ a, E.subtype (i a) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom a))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ a, φ (i a) = algebraMap S B (ψ a))

include hi hc in
theorem gain_multiple (z : E) (hz : High p (E.subtype z) (gain p)) :
    Multiple S (η (D.t 1)) (φ z) := by
  apply multiple_root D hp
  have hu : High p (E.subtype (z ^ p)) 1 := by
    rw [map_pow]
    rcases hz with he | he
    · exact .inl (by rw [he, zero_pow hpr.out.ne_zero])
    right
    rw [v_pow]
    exact (div_le_iff₀' rp).mp ((gain_gt (p := p)).le.trans he)
  have ht := coefficient_bound E i hi ψ φ hc (z ^ p) 1 (by rw [Nat.cast_one]; exact hu)
  unfold IntegralBound at ht
  rw [map_pow, pow_one] at ht
  exact ht

omit hp
variable {K : Type*} [NormedField K]

theorem Roots.code_one (Z : Roots p K) (s : ℕ) : Z.code s 1 = 0 :=
  (Z.prim s).pow_inj (Z.spec H_one).1 (pow_pos ppos _)
    (by rw [(Z.spec H_one).2, pow_zero])

theorem Roots.code_root (Z : Roots p K) {s : ℕ} (hs : 1 ≤ s) :
    Z.code s (Z.root 1) * p = p ^ s := by
  have hh : Z.root 1 ∈ H K p 1 := mem_H.mpr (Z.prim 1).pow_eq_one
  induction s, hs using Nat.le_induction with
  | base =>
    have h : Z.code 1 (Z.root 1) = 1 :=
      (Z.prim 1).pow_inj (Z.spec hh).1 (by rw [pow_one]; exact pgt)
        (by rw [(Z.spec hh).2, pow_one])
    rw [h, one_mul, pow_one]
  | succ s hs ih => rw [Z.code_succ (H_mono hs hh), mul_assoc, ih, pow_succ']

theorem twist_high {a : PadicAlgCl p} {r : ℝ} (ha : High p a r)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (t : ℕ) {n : ℕ} (hy : ξ ∈ H (PadicAlgCl p) p n) :
    High p (ξ ^ t * σ a) r := by
  have hs : High p (σ a) r := by
    rcases ha with h | h
    · exact .inl (by rw [h, map_zero])
    have he : ‖σ a‖ = ‖a‖ := (spectralNorm_eq_of_equiv σ a).symm
    exact .inr (by rw [v, he]; exact h)
  exact ((show High p (ξ ^ t) 0 from .inr (by rw [v_pow, H_v hy, mul_zero])).mul hs).mono
    (by rw [zero_add])

variable {N : ℕ → ℕ} {a : ℕ → PadicAlgCl p → PadicAlgCl p}
    (h : Approximation p ξ N a)
    (Z : Roots p (PadicAlgCl p)) (hZ : Z.root 1 = ξ)

include h hZ hp hi hc in
theorem near_branch (j : ℕ) (u z : S) (U : B) (hU : IsIntegral S U)
    (hu : U ^ (p ^ (N j)) = 1 + η (D.t 1) * η (u ^ p + p * z))
    (hξ : ξ ∈ E) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (t : ℕ) (C : PadicAlgCl p → E)
    (hC : ∀ y, E.subtype (C y) = twist (a j) σ.toAlgHom.toRingHom t y) :
    Multiple S (η (D.t 1)) ((∑ y ∈ H (PadicAlgCl p) p (N j),
      φ (C y) * U ^ (Z.code (N j) y)) - η (D.t 2) * η u) := by
  have hj : 1 ≤ N j := (one_le_two.trans h.start).trans (h.mono.monotone (Nat.zero_le _))
  have hr : ξ ^ p = 1 := by rw [← hZ]; simpa using (Z.prim 1).pow_eq_one
  have hm : ξ ∈ H (PadicAlgCl p) p (N j) :=
    H_mono hj (mem_H.mpr (by rw [pow_one, hr]))
  let θ : E := (⟨ξ, hξ⟩ : E) ^ t
  let X := φ θ * U ^ (Z.code (N j) ξ)
  let C₀ (y : PadicAlgCl p) : E := (if y = ξ then θ else 0) - (if y = 1 then 1 else 0)
  have hθ : E.subtype θ = ξ ^ t := by rw [show θ = _ from rfl, map_pow]; rfl
  have hx : X ^ p = 1 + η (D.t 1) * η (u ^ p + p * z) := by
    have hh : θ ^ p = 1 := E.subtype_injective
      (by rw [map_pow, hθ, ← pow_mul, mul_comm, pow_mul, hr, one_pow, map_one])
    rw [show X = _ from rfl, mul_pow, ← map_pow, hh, map_one, one_mul, ← pow_mul, ← hZ,
      Z.code_root hj, hu]
  have he : (∑ y ∈ H (PadicAlgCl p) p (N j), φ (C₀ y) * U ^ (Z.code (N j) y)) = X - 1 := by
    simp only [C₀, map_sub, sub_mul, sum_sub_distrib]
    simp only [apply_ite φ, map_zero, map_one, ite_mul, zero_mul, one_mul,
      sum_ite_eq', ite_eq_left hm, ite_eq_left H_one, Z.code_one, pow_zero]
    rfl
  have hd (y : PadicAlgCl p) (hy : y ∈ H (PadicAlgCl p) p (N j)) :
      High p (E.subtype (C y - C₀ y)) (gain p) := by
    have h₀ : E.subtype (C₀ y) = y ^ t * σ (delta ξ y) := by
      simp only [C₀, delta, map_sub, apply_ite, map_zero, map_one, hθ, mul_sub, mul_zero, mul_one]
      split_ifs <;> simp_all only [one_pow]
    rw [map_sub, hC, h₀, twist]
    change High p (y ^ t * σ (a j y) - y ^ t * σ (delta ξ y)) _
    rw [← mul_sub, ← map_sub]
    exact twist_high (h.near j y) σ t hy
  have hm' := Multiple.sum (S := S) (b := η (D.t 1)) (H (PadicAlgCl p) p (N j))
    (fun y ↦ φ (C y - C₀ y) * U ^ (Z.code (N j) y)) (fun y hy ↦
      (gain_multiple D hp E i hi ψ φ hc _ (hd y hy)).mul (hU.pow _))
  simp only [map_sub, sub_mul, sum_sub_distrib, he] at hm'
  simpa only [sub_add_sub_cancel] using hm'.add (root_near D hp u z hx)

end ScottishTwenty.Fourier
end
