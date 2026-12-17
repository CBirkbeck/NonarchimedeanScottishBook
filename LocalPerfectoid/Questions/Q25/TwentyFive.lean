module
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Stationary towers and the disc criterion in Problem 25

The statements here concern algebraic direct limits. The comparison with
perfectoid tilde-limits of rigid spaces is in the accompanying note.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive

section Stationary

variable {R : Type*} [CommRing R] (σ : R →+* R)

/-- The transition from stage i to stage j in a stationary tower. -/
def step (i j : ℕ) (_ : i ≤ j) : R →+* R := σ ^ (j - i)

instance stepSystem : DirectedSystem (fun _ : ℕ ↦ R) (step σ · · ·) where
  map_self i x := by simp [step]
  map_map k j i hij hjk x := by
    unfold step
    rw [show k - i = (k - j) + (j - i) by omega, pow_add]
    rfl

/-- The actual ring colimit of repeated application of σ. -/
abbrev Tower := DirectLimit (fun _ : ℕ ↦ R) (step σ)

/-- Roots in the direct limit correspond to roots after a finite number of pullbacks.
No injectivity assumption on σ is needed. -/
theorem surjective_power_iff (p : ℕ) :
    Function.Surjective (fun x : Tower σ ↦ x ^ p) ↔
    ∀ x : R, ∃ (n : ℕ) (y : R), (σ ^ n) x = y ^ p := by
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := h ⟦⟨0, x⟩⟧
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk (step σ) z
    change (⟦⟨i, y⟩⟧ : Tower σ) ^ p = ⟦⟨0, x⟩⟧ at hz
    rw [DirectLimit.npow_def] at hz
    obtain ⟨k, hik, h0, hk⟩ := Quotient.eq.mp hz
    exact ⟨k - 0, step σ i k hik y, hk.symm.trans (map_pow _ _ _)⟩
  · intro h z
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk (step σ) z
    obtain ⟨n, y, hy⟩ := h x
    refine ⟨⟦⟨i + n, y⟩⟧, ?_⟩
    change (⟦⟨i + n, y⟩⟧ : Tower σ) ^ p = ⟦⟨i, x⟩⟧
    rw [DirectLimit.npow_def]
    symm
    apply Quotient.sound
    refine ⟨i + n, Nat.le_add_right i n, le_rfl, ?_⟩
    change step σ i (i + n) _ x = step σ (i + n) (i + n) _ (y ^ p)
    simpa [step] using hy

end Stationary

section Disc
open Polynomial
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Substitution by the reduction of a map of the closed unit disc. -/
def substMap (F : k[X]) : k[X] →+* k[X] := eval₂RingHom C F

theorem substMap_apply (F G : k[X]) : substMap F G = G.comp F := rfl

theorem derivative_zero_iff (G : k[X]) :
    derivative G = 0 ↔ ∃ H : k[X], G = H ^ p := by
  constructor
  · intro hG
    obtain ⟨H, hH⟩ := Polynomial.map_surjective _ (surjective_frobenius k p) (contract p G)
    exact ⟨H, by rw [← map_frobenius_expand p, map_expand, hH,
      expand_contract p hG (Fact.out : p.Prime).ne_zero]⟩
  · rintro ⟨H, rfl⟩
    rw [derivative_pow, CharP.cast_eq_zero k p, C_0, zero_mul, zero_mul]

private theorem nonzero_pullback (F : k[X]) (hF : derivative F ≠ 0) (n : ℕ) :
    derivative ((substMap F ^ n) X) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change derivative (substMap F ((substMap F ^ n) X)) ≠ 0
    rw [substMap_apply, derivative_comp]
    refine mul_ne_zero hF fun h ↦ ?_
    rcases comp_eq_zero_iff.mp h with h' | ⟨_, h'⟩
    · exact ih h'
    · exact hF (by conv_lhs => rw [h']
                   exact derivative_C)

/-- The derivative of the first reduction is a complete test on the polynomial
colimit, even though a putative root might first appear arbitrarily far up the tower. -/
theorem disc_criterion (F : k[X]) :
    Function.Surjective (fun x : Tower (substMap F) ↦ x ^ p) ↔ derivative F = 0 := by
  rw [surjective_power_iff]
  constructor
  · intro h
    obtain ⟨n, y, hy⟩ := h X
    exact by_contra fun hF ↦ nonzero_pullback F hF n ((derivative_zero_iff p _).mpr ⟨y, hy⟩)
  · intro h G
    refine ⟨1, (derivative_zero_iff p _).mp ?_⟩
    rw [pow_one, substMap_apply, derivative_comp, h, zero_mul]

end Disc

section Multi
open MvPolynomial
variable {k ι : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Over a perfect field, the kernel of all partial derivatives is the image of Frobenius. -/
theorem pderiv_zero_iff (G : MvPolynomial ι k) :
    (∀ i, pderiv i G = 0) ↔ ∃ H : MvPolynomial ι k, G = H ^ p := by
  classical
  constructor
  · intro h
    have hd (m : ι →₀ ℕ) (hm : m ∈ G.support) (i : ι) : p ∣ m i := by
      by_cases hi : m i = 0
      · rw [hi]; exact dvd_zero _
      let a := m - Finsupp.single i 1
      have ha : a + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi
      have he := coeff_pderiv (i := i) G a
      rw [h i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ha, zero_eq_mul] at he
      have hz := he.resolve_left (mem_support_iff.mp hm)
      have hai : a i + 1 = m i := by simpa using congrArg (· i) ha
      rw [← hai, ← CharP.cast_eq_zero_iff k p, Nat.cast_add, Nat.cast_one]
      exact hz
    let rootMon := fun (m : ι →₀ ℕ) ↦ monomial (m.mapRange (· / p) (Nat.zero_div _))
      ((frobeniusEquiv k p).symm (G.coeff m))
    refine ⟨∑ m ∈ G.support, rootMon m, ?_⟩
    change G = frobenius (MvPolynomial ι k) p _
    rw [map_sum]
    refine (as_sum G).trans (Finset.sum_congr rfl ?_)
    intro m hm
    have he : p • m.mapRange (· / p) (Nat.zero_div _) = m := by
      ext i
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Nat.mul_div_cancel' (hd m hm i)
    unfold rootMon
    rw [frobenius_def, monomial_pow, he]
    exact congrArg (monomial m) ((frobeniusEquiv k p).apply_symm_apply _).symm
  · rintro ⟨H, rfl⟩ i
    rw [pderiv_pow, CharP.cast_eq_zero (MvPolynomial ι k) p, zero_mul, zero_mul]
end Multi

section Bound
variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V] {τ : L →+* L}
  (T : V →ₛₗ[τ] V)

private def kill (n : ℕ) : Submodule L V where
  carrier := {x | T^[n] x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change T^[n] x = 0 at hx
    change T^[n] y = 0 at hy
    change T^[n] (x + y) = 0
    rw [iterate_map_add T, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    have h (n : ℕ) : T^[n] (c • x) = τ^[n] c • T^[n] x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_smulₛₗ,
          Function.iterate_succ_apply', Function.iterate_succ_apply' T]
    change T^[n] x = 0 at hx
    change T^[n] (c • x) = 0
    rw [h, hx, smul_zero]

/-- In a finite dimensional space the nilpotence index of each vector for a
semilinear self-map is at most the dimension. The scalar map need not be onto. -/
theorem semilinear_bound [FiniteDimensional L V] (x : V) (n : ℕ) (h : T^[n] x = 0) :
    T^[Module.finrank L V] x = 0 := by
  have up (m : ℕ) : kill T m ≤ kill T (m + 1) := by
    intro y hy
    change T^[m] y = 0 at hy
    change T^[m + 1] y = 0
    rw [Function.iterate_succ_apply', hy, map_zero]
  have stable : ∃ m ≤ Module.finrank L V, kill T m = kill T (m + 1) := by
    by_contra! hn
    have rank (j : ℕ) (hj : j ≤ Module.finrank L V + 1) :
        j ≤ Module.finrank L (kill T j) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
          (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (up j) (hn j (by omega)))))
    exact Nat.not_succ_le_self _ ((rank _ le_rfl).trans (Submodule.finrank_le _))
  obtain ⟨m, hm, e⟩ := stable
  have down (j : ℕ) (y : V) (hy : T^[j] y = 0) : T^[m] y = 0 := by
    induction j generalizing y with
    | zero => simp only [Function.iterate_zero_apply] at hy; simp [hy]
    | succ j ih =>
      rw [Function.iterate_succ_apply] at hy
      change y ∈ kill T m
      rw [e]
      change T^[m + 1] y = 0
      rw [Function.iterate_succ_apply]
      exact ih _ hy
  exact (monotone_nat_of_le_succ up hm : kill T m ≤ kill T (Module.finrank L V))
    (show x ∈ kill T m from down _ _ h)
end Bound

section Polydisc
open MvPolynomial
variable {k ι : Type*} [Field k] [Fintype ι]
  (σ : MvPolynomial ι k →ₐ[k] MvPolynomial ι k)

private theorem chain (i : ι) (f : MvPolynomial ι k) :
    pderiv i (σ f) = ∑ j, σ (pderiv j f) * pderiv i (σ (X j)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f a hf =>
    simp only [map_mul, pderiv_mul, hf, map_add, pderiv_X, Pi.single_apply,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [mul_right_comm]
    · simp [apply_ite σ, mul_ite, ite_mul]

variable {L : Type*} [Field L] (j : MvPolynomial ι k →+* L) (τ : L →+* L)

private def tangent : (ι → L) →ₛₗ[τ] (ι → L) where
  toFun v i := ∑ a, τ (v a) * j (pderiv i (σ (X a)))
  map_add' v w := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by ext i; simp [mul_assoc, Finset.mul_sum]

private theorem pull_iter (hτ : ∀ a, τ (j a) = j (σ a)) (f : MvPolynomial ι k) (n : ℕ) :
    (tangent σ j τ)^[n] (fun i ↦ j (pderiv i f)) =
    fun i ↦ j (pderiv i ((σ.toRingHom ^ n) f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ext i
    change (∑ a, τ (j (pderiv a ((σ.toRingHom ^ n) f))) * j (pderiv i (σ (X a)))) =
      j (pderiv i (σ ((σ.toRingHom ^ n) f)))
    rw [chain, map_sum]
    simp only [hτ, map_mul]

private theorem eventual_jacobian (hinj : Function.Injective σ) (f : MvPolynomial ι k)
    (n : ℕ) (h : ∀ i, pderiv i ((σ.toRingHom ^ n) f) = 0) :
    ∀ i, pderiv i ((σ.toRingHom ^ Fintype.card ι) f) = 0 := by
  let L := FractionRing (MvPolynomial ι k)
  let j := algebraMap (MvPolynomial ι k) L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let τ : L →+* L := IsFractionRing.map (j := σ.toRingHom) hinj
  have hτ : ∀ a, τ (j a) = j (σ a) := by
    intro a
    simp [τ, j, IsFractionRing.map]
  have h0 : (tangent σ j τ)^[n] (fun i ↦ j (pderiv i f)) = 0 := by
    rw [pull_iter σ j τ hτ]
    ext i
    rw [h i, map_zero, Pi.zero_apply]
  have h1 := semilinear_bound _ _ _ h0
  rw [Module.finrank_pi, pull_iter σ j τ hτ] at h1
  intro i
  exact hj ((congrFun h1 i).trans (map_zero j).symm)

/-- Let σ be the injective homomorphism on the reduced coordinate algebra of a
d-dimensional closed polydisc. Frobenius on the stationary direct limit is surjective
exactly when all entries of the Jacobian of the d-th iterate vanish. -/
theorem polydisc_criterion (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hinj : Function.Injective σ) :
    Function.Surjective (fun x : Tower σ.toRingHom ↦ x ^ p) ↔
    ∀ a i : ι, pderiv i ((σ.toRingHom ^ Fintype.card ι) (X a)) = 0 := by
  rw [surjective_power_iff]
  constructor
  · intro h a
    obtain ⟨n, y, hy⟩ := h (X a)
    exact eventual_jacobian σ hinj _ n ((pderiv_zero_iff p _).mpr ⟨y, hy⟩)
  · intro h f
    refine ⟨Fintype.card ι, (pderiv_zero_iff p _).mp ?_⟩
    intro i
    have he (u : MvPolynomial ι k) : (σ.toRingHom ^ Fintype.card ι) u = (σ ^ Fintype.card ι) u := by
      simp [AlgHom.coe_pow]
    simp only [he] at h ⊢
    rw [chain]
    exact Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ (h a i)

end Polydisc
end ScottishTwentyFive
