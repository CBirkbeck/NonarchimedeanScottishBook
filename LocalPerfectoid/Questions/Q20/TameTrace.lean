module
public import LocalPerfectoid.Questions.Q20.TamePoints
public import LocalPerfectoid.Questions.Q20.Envelope

/-! # Descent of the sum of character coordinates through a Swan extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Finset Function

variable {T R : Type} [CommRing T] [CommRing R] [Algebra T R] {m : ℕ}
    (z : R) (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0)

def weights (z : R) (m : ℕ) (i : Fin m) : R := z ^ i.val

include hz in
lemma sum_weights (a : T) (n : ℕ) :
    (∑ i : Fin m, (aeval (weights z m) (C a * X ^ n)) i) =
      algebraMap T R (if m ∣ n then (m : T) * a else 0) := by
  rw [map_mul, aeval_C, map_pow, aeval_X]
  change (∑ i : Fin m, algebraMap T R a * (z ^ i.val) ^ n) = _
  simp_rw [pow_right_comm z _ n]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (z ^ n) ^ i), hz]
  split <;> simp [mul_comm]

variable (T)

def family : Subalgebra T (Fin m → R) :=
  (aeval (R := T) (weights z m)).range

def lattice : Subalgebra T (Fin m → R) :=
  Envelope.ring (family T z)

lemma lattice_swan [Algebra.IsIntegral T R] (hr : SwanSeminormal R) :
    SwanSeminormal (lattice (m := m) T z) := by
  have : IsScalarTower T R (Fin m → R) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral R (Fin m → R) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsIntegral T (Fin m → R) := Algebra.IsIntegral.trans R
  apply Envelope.swan
  intro a b h
  choose x hx hx' using fun i ↦ hr (a i) (b i) (congrFun h i)
  exact ⟨x, funext hx, funext hx'⟩

variable {T}

include hz in
lemma sum_poly (P : T[X]) :
    ∃ a : T, algebraMap T R a = ∑ i : Fin m, (aeval (weights z m) P) i := by
  induction P using Polynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [map_add, ha, hb, Pi.add_apply, sum_add_distrib]⟩
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact ⟨_, (sum_weights z hz a n).symm⟩

include hz in
theorem sum_lattice [Algebra.IsIntegral T R] [IsReduced R] (hi : Injective (algebraMap T R))
    (hs : SwanSeminormal T) (x : lattice (m := m) T z) :
    ∃ a : T, algebraMap T R a = ∑ i, x.val i := by
  apply Descent.integral_descent hi hs
  intro q hq
  obtain ⟨s, hs', b, hb⟩ := x.property q hq
  obtain ⟨P, hP⟩ := b.property
  obtain ⟨a, ha⟩ := sum_poly z hz P
  change aeval (weights z m) P = b.val at hP
  rw [hP] at ha
  refine ⟨s, a, hs', ?_⟩
  rw [ha, mul_sum, ← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  let e := Pi.evalRingHom (fun _ : Fin m ↦ R) i
  obtain ⟨n, hn⟩ := hb
  have h := Ideal.mem_map_of_mem e hn
  rw [Ideal.map_map, map_pow, map_sub, map_mul] at h
  exact ⟨n, h⟩

end ScottishTwenty.Tame
end
