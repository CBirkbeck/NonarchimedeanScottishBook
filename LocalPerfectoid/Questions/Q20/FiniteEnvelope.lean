module
public import LocalPerfectoid.Questions.Q20.FiniteCompletion
import Mathlib.Tactic.Ring

/-! # Equivariant ambient rings and invariant elements of the fibrewise envelope -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open SwanAscent Descent

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {G : Type} [Group G]

theorem swan_unique [IsReduced R] {x y : R} (h₂ : x ^ 2 = y ^ 2) (h₃ : x ^ 3 = y ^ 3) : x = y := by
  apply sub_eq_zero.mp
  apply IsReduced.eq_zero
  refine ⟨3, ?_⟩
  rw [show (x - y) ^ 3 = 4 * (x ^ 3 - y ^ 3) - 3 * (x + y) * (x ^ 2 - y ^ 2) by ring, h₂, h₃]
  simp

variable [Algebra A B] [MulSemiringAction G B]

theorem swan_fixed (A B G : Type) [CommRing A] [CommRing B] [Group G] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] (hs : SwanSeminormal B) :
    SwanSeminormal (FixedPoints.subalgebra A B G) := by
  have := reduced_of_swan hs
  intro a b he
  obtain ⟨x, hx, hy⟩ := hs a.val b.val (congrArg Subtype.val he)
  refine ⟨⟨x, ?_⟩, Subtype.ext hx, Subtype.ext hy⟩
  intro g
  change g • x = x
  apply swan_unique
  · rw [← smul_pow', hx]
    exact a.property g
  · rw [← smul_pow', hy]
    exact b.property g

local instance (q : Primes B) : q.val.IsPrime := q.property

/-- An equivariant embedding into a Swan-seminormal integral extension. -/
theorem ambient (A B G : Type) [CommRing A] [CommRing B] [Group G] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsIntegral A B] [IsReduced B] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.IsIntegral A R)
      (_ : IsReduced R) (_ : MulSemiringAction G R) (_ : SMulCommClass G A R) (i : B →ₐ[A] R),
        Injective i ∧ SwanSeminormal R ∧ ∀ (g : G) (x : B), g • i x = i (g • x) := by
  let P := Points B
  have : IsScalarTower A B P := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    funext q
    exact IsScalarTower.algebraMap_apply A B q.val.ResidueField a
  let e := IsScalarTower.toAlgHom A B P
  let Q := G → P
  let r : B →ₐ[A] Q := AlgHom.pi (fun g : G ↦ e.comp (MulSemiringAction.toAlgHom A B g))
  let s (g : G) : Q →ₐ[A] Q :=
    AlgHom.pi (fun h : G ↦ Pi.evalAlgHom A (fun _ : G ↦ P) (h * g))
  let R := integralClosure A Q
  let i : B →ₐ[A] R := r.codRestrict R fun x ↦ (Algebra.IsIntegral.isIntegral (R := A) x).map r
  let u (g : G) : R →ₐ[A] R := ((s g).comp R.val).codRestrict R fun x ↦
    (show IsIntegral A x.val from x.property).map (s g)
  let act : MulSemiringAction G R := {
    smul g x := u g x
    one_smul x := Subtype.ext (funext fun k ↦ congrArg x.val (mul_one k))
    mul_smul g h x := Subtype.ext (funext fun k ↦ congrArg x.val (mul_assoc k g h).symm)
    smul_zero g := map_zero (u g)
    smul_add g := map_add (u g)
    smul_one g := map_one (u g)
    smul_mul g := map_mul (u g) }
  have hcomm : SMulCommClass G A R := comm_of_fix (fun g a ↦ (u g).commutes a)
  have red : IsReduced R := by
    constructor
    rintro z ⟨m, hm⟩
    apply Subtype.ext
    funext k q
    apply IsReduced.eq_zero
    exact ⟨m, congrArg (fun w : R ↦ w.val k q) hm⟩
  refine ⟨R, _, _, inferInstance, red, act, hcomm, i, ?_, ?_, ?_⟩
  · intro x y h
    have H : e ((1 : G) • x) = e ((1 : G) • y) := congrArg (fun z : R ↦ z.val 1) h
    rw [one_smul, one_smul] at H
    exact faithful H
  · intro a b he
    choose z hz hz' using fun (k : G) (q : Primes B) ↦ field_root
      (a.val k q) (b.val k q) (congrArg (fun w : R ↦ w.val k q) he)
    have he₁ : (z : Q) ^ 2 = a.val := funext fun k ↦ funext (hz k)
    have he₂ : (z : Q) ^ 3 = b.val := funext fun k ↦ funext (hz' k)
    have hi : IsIntegral A z := IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [he₁]; exact a.property)
    exact ⟨⟨z, hi⟩, Subtype.ext he₁, Subtype.ext he₂⟩
  · intro g x
    apply Subtype.ext
    funext k
    exact congrArg e (mul_smul k g x)

variable [Algebra A R] [MulSemiringAction G R] [SMulCommClass G A R] [Fintype G]

/-- Averaging in the reduced fibre over the invariant base. -/
theorem envelope_fixed [Algebra.IsIntegral A R] [IsReduced R] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A R)) (hs : SwanSeminormal A)
    (hu : IsUnit (Fintype.card G : A)) (i : B →ₐ[A] R)
    (he : ∀ (g : G) (b : B), g • i b = i (g • b))
    {x : R} (hx : x ∈ Envelope.ring i.range) (hf : ∀ g : G, g • x = x) :
    ∃ a, algebraMap A R a = x := by
  apply integral_descent hi hs
  intro q hq
  obtain ⟨s, hs', b, hb⟩ := hx q hq
  obtain ⟨c, hc⟩ := b.property
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) _ (trace_fixed (G := G) c)
  let n := Fintype.card G
  have hn : (n : A) ∉ q := fun h ↦ hq.ne_top (Ideal.eq_top_of_isUnit_mem q h hu)
  refine ⟨(n : A) * s, a, fun h ↦ (hq.mem_or_mem h).elim hn hs', ?_⟩
  let I := (q.map (algebraMap A R)).radical
  have H (g : G) : algebraMap A R s * x - i (g • c) ∈ I := by
    let v := MulSemiringAction.toAlgHom A R g
    have h := Envelope.stable_radical v q hb
    rw [map_sub, map_mul, v.commutes, ← hc] at h
    change algebraMap A R s * (g • x) - g • i c ∈ I at h
    rw [hf, he] at h
    exact h
  have ht := I.sum_mem (fun g (_ : g ∈ univ) ↦ H g)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← map_sum, ← ha, i.commutes,
    ← mul_assoc] at ht
  rw [map_mul, map_natCast]
  exact ht

end ScottishTwenty.Solvable
end
