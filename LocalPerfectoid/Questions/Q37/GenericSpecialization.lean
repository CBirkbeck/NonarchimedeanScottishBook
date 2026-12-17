module

public import LocalPerfectoid.Questions.Q37.GenericRank
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Specialization and the Jacobian rank

A domain of characteristic zero separated for the topology of an ideal
of the coefficient ring admits no nonzero relative derivation if its
reduction is finite over the coefficients. We apply Cayley–Hamilton to
multiplication operators on the completed module. Differentiating their
relations by commutation avoids any reducedness or flatness requirement
on the completed algebra.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtySeven.Horizontal

open Polynomial Module

section Operators

variable {A S C E : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing C] [Ring E] [Algebra C E]
    (f : S →+* E) (D : Derivation A S S) (u : E)
    (h : ∀ y, u * f y - f y * u = f (D y))

private theorem bracket_mul (u x y : E) :
    u * (x * y) - (x * y) * u = (u * x - x * u) * y + x * (u * y - y * u) := by
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

private theorem commute_image (a b : S) : f a * f b = f b * f a := by
  rw [← map_mul, mul_comm, map_mul]

include h in
private theorem bracket_aeval (x : S) (p : C[X]) :
    u * aeval (f x) p - aeval (f x) p * u = f (D x) * aeval (f x) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [derivative_C, map_zero, mul_zero, aeval_C, Algebra.commutes a u, sub_self]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, mul_add, add_mul, add_sub_add_comm, hp, hq, mul_add]
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (Polynomial.C a) X, mul_assoc, derivative_mul,
      derivative_X, one_mul, map_mul, aeval_X, bracket_mul, h, ih, map_add, map_mul _ X,
      aeval_X, mul_add, ← mul_assoc (f x), commute_image f x (D x), mul_assoc]

include h in
private theorem differentiate_annihilator (x y : S) (p : C[X])
    (hp : f y * aeval (f x) p = 0) :
    f (y * y * D x) * aeval (f x) (derivative p) = 0 := by
  have hd := bracket_mul u (f y) (aeval (f x) p)
  rw [hp, mul_zero, zero_mul, sub_zero, h, bracket_aeval f D u h] at hd
  have he := congrArg (fun z ↦ f y * z) hd
  rw [mul_zero, mul_add, ← mul_assoc, commute_image f y (D y), mul_assoc, hp,
    mul_zero, zero_add] at he
  rw [map_mul, map_mul, mul_assoc, mul_assoc]
  exact he.symm

include h in
private theorem no_annihilator [IsDomain S] [CharZero S] (hf : Function.Injective f)
    (x : S) (hx : D x ≠ 0) (n : ℕ) (p : C[X]) (hdeg : p.natDegree ≤ n)
    (a : S) (ha : a ≠ 0) (hc : algebraMap C E (p.coeff n) = f a)
    (y : S) (hy : y ≠ 0) : f y * aeval (f x) p ≠ 0 := by
  induction n generalizing p a y with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), aeval_C, hc, ← map_mul]
    exact fun e ↦ mul_ne_zero hy ha (hf (e.trans (map_zero f).symm))
  | succ n ih =>
    intro hp
    apply ih p.derivative ((natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr hdeg))
      (a * (n + 1 : S)) (mul_ne_zero ha (by exact_mod_cast Nat.succ_ne_zero n)) _
      (y * y * D x) (mul_ne_zero (mul_ne_zero hy hy) hx)
      (differentiate_annihilator f D u h x y p hp)
    rw [coeff_derivative, map_mul, hc, map_add, map_natCast, map_one, map_mul, map_add,
      map_natCast, map_one]

include h in
/-- A faithful representation with integral multiplication operators cannot
implement a nonzero derivation by commutators in characteristic zero. -/
theorem zero_of_integral_operators [IsDomain S] [CharZero S] (hf : Function.Injective f)
    (hint : ∀ x, IsIntegral C (f x)) (x : S) : D x = 0 := by
  obtain ⟨p, hp, he⟩ := hint x
  by_contra hx
  apply no_annihilator f D u h hf x hx p.natDegree p le_rfl 1 one_ne_zero _ 1 one_ne_zero
  · change aeval (f x) p = 0 at he; rw [he, mul_zero]
  · rw [show p.coeff p.natDegree = 1 from hp, map_one, map_one]

end Operators

section Completion
open AdicCompletion

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (I : Ideal A)

/-- Lifts of finitely many generators modulo the ideal suffice on the completion. -/
theorem completion_finite_of_fibre
    [Module.Finite A (S ⧸ (I • ⊤ : Submodule A S))] :
    Module.Finite (AdicCompletion I A) (AdicCompletion I S) := by
  let N := (I • ⊤ : Submodule A S)
  obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin' A (S ⧸ N)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property N.mkQ g N.mkQ_surjective
  have hs : Function.Surjective (AdicCompletion.map I f) :=
    map_surjective_of_mkQ_comp_surjective (show Function.Surjective (N.mkQ ∘ₗ f) by
      rw [hf]; exact hg)
  let e := piEquivOfFintype I (fun _ : Fin d ↦ A)
  let g : (Fin d → AdicCompletion I A) →ₗ[AdicCompletion I A] AdicCompletion I S :=
    (AdicCompletion.map I f).comp e.symm.toLinearMap
  exact Module.Finite.of_surjective g (hs.comp e.symm.surjective)

/-- Multiplication by an element of the original algebra, on its module completion. -/
def completedMul : S →+* End (AdicCompletion I A) (AdicCompletion I S) where
  toFun a := AdicCompletion.map I (LinearMap.mulLeft A a)
  map_add' a b := by
    rw [show LinearMap.mulLeft A (a + b) =
      LinearMap.mulLeft A a + LinearMap.mulLeft A b by ext; simp [add_mul], map_add]
  map_zero' := by rw [show LinearMap.mulLeft A (0 : S) = 0 by ext; simp, AdicCompletion.map_zero]
  map_one' := by rw [LinearMap.mulLeft_one, AdicCompletion.map_id]; rfl
  map_mul' a b := by
    rw [LinearMap.mulLeft_mul, ← AdicCompletion.map_comp, Module.End.mul_eq_comp]

theorem completedMul_injective [IsHausdorff I S] :
    Function.Injective (completedMul (S := S) I) := by
  intro x y h
  have he := congrArg (fun w : End (AdicCompletion I A) (AdicCompletion I S) ↦
    w (AdicCompletion.of I S 1)) h
  change AdicCompletion.map I (LinearMap.mulLeft A x) (AdicCompletion.of I S 1) =
    AdicCompletion.map I (LinearMap.mulLeft A y) (AdicCompletion.of I S 1) at he
  rw [AdicCompletion.map_of, AdicCompletion.map_of, AdicCompletion.of_inj] at he
  simpa using he

private theorem completed_bracket (D : Derivation A S S) (x : S) :
    AdicCompletion.map I D.toLinearMap * completedMul I x -
      completedMul I x * AdicCompletion.map I D.toLinearMap = completedMul I (D x) := by
  change AdicCompletion.map I D.toLinearMap * AdicCompletion.map I (LinearMap.mulLeft A x) -
    AdicCompletion.map I (LinearMap.mulLeft A x) * AdicCompletion.map I D.toLinearMap =
    AdicCompletion.map I (LinearMap.mulLeft A (D x))
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, AdicCompletion.map_comp,
    AdicCompletion.map_comp, ← map_sub]
  congr 1
  apply LinearMap.ext
  intro y
  change D (x * y) - x * D y = D x * y
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm]

/-- The specialization step. Only separatedness and finite reduction are needed. -/
theorem derivation_zero_of_finite_fibre [IsDomain S] [CharZero S]
    [IsHausdorff I S] [Module.Finite A (S ⧸ (I • ⊤ : Submodule A S))]
    (D : Derivation A S S) (x : S) : D x = 0 := by
  let : Module.Finite (AdicCompletion I A) (AdicCompletion I S) :=
    completion_finite_of_fibre I
  exact zero_of_integral_operators (C := AdicCompletion I A)
    (completedMul I) D (AdicCompletion.map I D.toLinearMap) (completed_bracket I D)
    (completedMul_injective I) (fun y ↦ Algebra.IsIntegral.isIntegral _) x

/-- For a noetherian domain separatedness follows from the nonempty fibre. -/
theorem derivation_zero_of_specialization [IsDomain S] [CharZero S] [IsNoetherianRing S]
    (hne : I.map (algebraMap A S) ≠ ⊤)
    [Module.Finite A (S ⧸ I.map (algebraMap A S))]
    (D : Derivation A S S) (x : S) : D x = 0 := by
  let : IsHausdorff I S :=
    (IsHausdorff.map_algebraMap_iff (S := S)).mp (IsHausdorff.of_isDomain _ hne)
  let : Module.Finite A (S ⧸ (I • ⊤ : Submodule A S)) := by
    rw [Ideal.smul_top_eq_map]
    exact (inferInstance : Module.Finite A (S ⧸ I.map (algebraMap A S)))
  exact derivation_zero_of_finite_fibre I D x

end Completion

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [TopologicalSpace B] [IsTopologicalRing B] {n d : ℕ}
    (P : Ideal B) [P.IsPrime] (D : Fin n → Derivation R B B)

/-- A nonempty fibre finite over d closed coordinates forces Jacobian rank
at least n - d at the generic point of the quotient in characteristic zero. -/
theorem rank_bound_of_specialization (L : Fin d → B) (T : Fin n → B)
    (hT : ∀ i j, D i (T j) = if i = j then 1 else 0)
    (hD : ∀ i, Continuous (D i)) (hP : IsClosed (P : Set B))
    [CharZero (B ⧸ P)] [IsNoetherianRing (B ⧸ P)]
    (I : Ideal (Algebra.adjoin R (Set.range L)).topologicalClosure)
    (hne : I.map (algebraMap _ (B ⧸ P)) ≠ ⊤)
    [Module.Finite (Algebra.adjoin R (Set.range L)).topologicalClosure
      ((B ⧸ P) ⧸ I.map (algebraMap _ (B ⧸ P)))] :
    n ≤ jacRank P D + d := by
  by_contra! h
  obtain ⟨δ, i, hi⟩ := exists_derivation_of_rank_lt P D L T hT hD hP h
  exact hi (derivation_zero_of_specialization I hne δ _)

end ScottishThirtySeven.Horizontal
