module
public import LocalPerfectoid.Questions.Q20.DeepApprox
public import LocalPerfectoid.Questions.Q20.Stage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Congruences for arbitrary p-power Kummer branches -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open Finset
open scoped Classical

variable {B S : Type*} [CommRing B] [CommRing S] [Algebra S B]
    {p : ℕ} [hpr : Fact p.Prime] (D : Kummer.Data p S)
    (hp : IsUnit (p : B)) {ξ : PadicAlgCl p} {x y : B}
local notation "η" => algebraMap S B

variable {k : ℕ}
include hp
theorem multiple_root (hx : Multiple S (p : B) (x ^ (p ^ k))) :
    Multiple S (η (D.t k)) x := by
  obtain ⟨y, hy⟩ := (unit_root D hp k).dvd (a := x)
  obtain ⟨z, hz, he⟩ := hx
  refine ⟨y, IsIntegral.of_pow (pow_pos hpr.out.pos k) ?_, hy⟩
  have hc : (p : B) = η D.e.val * (η (D.t k)) ^ (p ^ k) := by
    rw [← map_natCast η, D.base, ← map_pow, D.root_compat, map_mul]
  rw [hy, mul_pow, hc, mul_comm (η D.e.val), mul_assoc] at he
  rw [((unit_root D hp _).pow _).mul_left_cancel he]
  exact (isIntegral_algebraMap).mul hz

theorem root_near (u z : S) (hx : x ^ (p ^ k) = 1 + η (u ^ (p ^ k) + p * z)) :
    Multiple S (η (D.t k)) (x - 1 - η u) := by
  let I := integralClosure S B
  let τ := algebraMap S I
  have hi : IsIntegral S x := IsIntegral.of_pow (pow_pos hpr.out.pos k)
    (hx.symm ▸ (isIntegral_one.add isIntegral_algebraMap))
  let X : I := ⟨x, hi⟩
  have hX : X ^ (p ^ k) = 1 + τ (u ^ (p ^ k) + p * z) := by
    ext
    exact hx
  have he : (p : I) ∣ (X - (1 + τ u)) ^ (p ^ k) := by
    apply (hpr.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all X (1 + τ u)) k).mpr
    obtain ⟨r, hr⟩ := (Commute.all (1 : I) (τ u)).exists_add_pow_prime_pow_eq hpr.out k
    rw [hX, hr, one_pow, map_add, map_mul, map_natCast, map_pow]
    exact ⟨τ z - τ u * r, by ring⟩
  obtain ⟨r, hr⟩ := he
  apply multiple_root D hp (k := k)
  exact ⟨r, r.property, by rw [sub_sub]; exact congrArg Subtype.val hr⟩

variable (E : Subfield (PadicAlgCl p)) (i : ℤ_[p] →+* E)
    (hi : ∀ a, E.subtype (i a) = algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom a))
    (ψ : ℤ_[p] →+* S) (φ : E →+* B)
    (hc : ∀ a, φ (i a) = algebraMap S B (ψ a))

include hi hc in
theorem gain_multiple (z : E) (hz : High p (E.subtype z) (gain p k)) :
    Multiple S (η (D.t k)) (φ z) := by
  apply multiple_root D hp (k := k)
  have hu : High p (E.subtype (z ^ (p ^ k))) 1 := by
    rw [map_pow]
    rcases hz with he | he
    · exact .inl (by rw [he, zero_pow (pow_ne_zero _ hpr.out.ne_zero)])
    right
    rw [v_pow, Nat.cast_pow]
    rw [gain_eq] at he
    exact (div_le_iff₀' (pow_pos rp _)).mp he
  have ht := coefficient_bound E i hi ψ φ hc (z ^ (p ^ k)) 1 (by rw [Nat.cast_one]; exact hu)
  unfold IntegralBound at ht
  rw [map_pow, pow_one] at ht
  exact ht

omit hp
variable {K : Type*} [NormedField K]

theorem code_root (Z : Roots p K) {s : ℕ} (hk : 0 < k) (hs : k ≤ s) :
    Z.code s (Z.root k) * p ^ k = p ^ s := by
  have hh : Z.root k ∈ H K p k := mem_H.mpr (Z.prim k).pow_eq_one
  induction s, hs using Nat.le_induction with
  | base =>
    have h : Z.code k (Z.root k) = 1 :=
      (Z.prim k).pow_inj (Z.spec hh).1 (one_lt_pow₀ pgt hk.ne')
        (by rw [(Z.spec hh).2, pow_one])
    rw [h, one_mul]
  | succ s hs ih => rw [Z.code_succ (H_mono hs hh), mul_assoc, ih, pow_succ']

variable {N : ℕ → ℕ} {a : ℕ → PadicAlgCl p → PadicAlgCl p}
    (h : Approximation p k ξ N a)
    (Z : Roots p (PadicAlgCl p)) (hZ : Z.root k = ξ)

include h hZ hp hi hc in
theorem near_branch (hk : 0 < k) (j : ℕ) (u z : S) (U : B) (hU : IsIntegral S U)
    (hu : U ^ (p ^ (N j)) = 1 + η (u ^ (p ^ k) + p * z))
    (hξ : ξ ∈ E) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (t : ℕ) (C : PadicAlgCl p → E)
    (hC : ∀ y, E.subtype (C y) = twist (a j) σ.toAlgHom.toRingHom t y) :
    Multiple S (η (D.t k)) ((∑ y ∈ H (PadicAlgCl p) p (N j),
      φ (C y) * U ^ (Z.code (N j) y)) - η u) := by
  have hj : k ≤ N j := h.start.trans (h.mono.monotone (Nat.zero_le _))
  have hr : ξ ^ (p ^ k) = 1 := by rw [← hZ]; exact (Z.prim k).pow_eq_one
  have hm : ξ ∈ H (PadicAlgCl p) p (N j) :=
    H_mono hj (mem_H.mpr hr)
  let θ : E := (⟨ξ, hξ⟩ : E) ^ t
  let X := φ θ * U ^ (Z.code (N j) ξ)
  let C₀ (y : PadicAlgCl p) : E := (if y = ξ then θ else 0) - (if y = 1 then 1 else 0)
  have hθ : E.subtype θ = ξ ^ t := by rw [show θ = _ from rfl, map_pow]; rfl
  have hx : X ^ (p ^ k) = 1 + η (u ^ (p ^ k) + p * z) := by
    have hh : θ ^ (p ^ k) = 1 := E.subtype_injective
      (by rw [map_pow, hθ, ← pow_mul, mul_comm, pow_mul, hr, one_pow, map_one])
    rw [show X = _ from rfl, mul_pow, ← map_pow, hh, map_one, one_mul, ← pow_mul, ← hZ,
      code_root Z hk hj, hu]
  have he : (∑ y ∈ H (PadicAlgCl p) p (N j), φ (C₀ y) * U ^ (Z.code (N j) y)) = X - 1 := by
    simp only [C₀, map_sub, sub_mul, sum_sub_distrib]
    simp only [apply_ite φ, map_zero, map_one, ite_mul, zero_mul, one_mul,
      sum_ite_eq', ite_eq_left hm, ite_eq_left H_one, Z.code_one, pow_zero]
    rfl
  have hd (y : PadicAlgCl p) (hy : y ∈ H (PadicAlgCl p) p (N j)) :
      High p (E.subtype (C y - C₀ y)) (gain p k) := by
    have h₀ : E.subtype (C₀ y) = y ^ t * σ (delta ξ y) := by
      simp only [C₀, delta, map_sub, apply_ite, map_zero, map_one, hθ, mul_sub, mul_zero, mul_one]
      split_ifs <;> simp_all only [one_pow]
    rw [map_sub, hC, h₀, twist]
    change High p (y ^ t * σ (a j y) - y ^ t * σ (delta ξ y)) _
    rw [← mul_sub, ← map_sub]
    exact twist_high (h.near j y) σ t hy
  have hm' := Multiple.sum (S := S) (b := η (D.t k)) (H (PadicAlgCl p) p (N j))
    (fun y ↦ φ (C y - C₀ y) * U ^ (Z.code (N j) y)) (fun y hy ↦
      (gain_multiple D hp E i hi ψ φ hc _ (hd y hy)).mul (hU.pow _))
  simp only [map_sub, sub_mul, sum_sub_distrib, he] at hm'
  simpa only [sub_add_sub_cancel] using hm'.add (root_near D hp u z hx)

end ScottishTwenty.Fourier.Deep
end
