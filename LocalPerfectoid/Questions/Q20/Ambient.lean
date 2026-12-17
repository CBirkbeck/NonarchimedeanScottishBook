module
public import LocalPerfectoid.Questions.Q20.SwanAscent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # An equivariant integral ambient algebra from residue fields -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function SwanAscent

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

local instance (q : Primes B) : q.val.IsPrime := q.property

private lemma nil {x : B} (h : algebraMap B (Points B) x = 0) : IsNilpotent x := by
  have h' : x ∈ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro q ⟨_, hq⟩
    apply Ideal.algebraMap_residueField_eq_zero.mp
    exact congrFun h ⟨q, hq⟩
  exact h'

theorem ambient [IsReduced A] [Algebra.IsIntegral A B] [NeZero n]
    (h : Injective (algebraMap A B)) (g : B →ₐ[A] B) (hg : ∀ z, g^[n] z = z) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.IsIntegral A R)
      (_ : IsReduced R) (i : B →ₐ[A] R) (u : R →ₐ[A] R),
      Injective (algebraMap A R) ∧ SwanSeminormal R ∧ (∀ z, u^[n] z = z) ∧
      (∀ x, u (i x) = i (g x)) ∧ (∀ x, i x = 0 → IsNilpotent x) := by
  let P := Points B
  have : IsScalarTower A B P := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    funext q
    exact IsScalarTower.algebraMap_apply A B q.val.ResidueField a
  let e := IsScalarTower.toAlgHom A B P
  let Q := ZMod n → P
  let r : B →ₐ[A] Q := AlgHom.pi (fun k : ZMod n ↦ e.comp (g ^ k.val))
  let s : Q →ₐ[A] Q := AlgHom.pi (fun k : ZMod n ↦ Pi.evalAlgHom A (fun _ : ZMod n ↦ P) (k + 1))
  let R := integralClosure A Q
  let i : B →ₐ[A] R := r.codRestrict R fun x ↦ (Algebra.IsIntegral.isIntegral (R := A) x).map r
  let u : R →ₐ[A] R := (s.comp R.val).codRestrict R fun x ↦ (show IsIntegral A x.val from
    x.property).map s
  have hn (x : B) (hx : i x = 0) : IsNilpotent x := by
    have H : e ((g ^ (0 : ZMod n).val) x) = 0 := congrArg (fun z : R ↦ z.val 0) hx
    rw [ZMod.val_zero, pow_zero] at H
    exact nil H
  have red : IsReduced R := by
    constructor
    rintro z ⟨m, hm⟩
    apply Subtype.ext
    funext k q
    apply IsReduced.eq_zero
    exact ⟨m, congrArg (fun w : R ↦ w.val k q) hm⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, red, i, u, ?_, ?_, ?_, ?_, hn⟩
  · intro x y he
    apply sub_eq_zero.mp
    obtain ⟨m, hm⟩ := hn (algebraMap A B (x - y)) (by rw [i.commutes, map_sub, he, sub_self])
    exact IsReduced.eq_zero _ ⟨m, h (by rw [map_pow, hm, map_zero])⟩
  · intro a b he
    choose z hz hz' using fun (k : ZMod n) (q : Primes B) ↦ field_root
      (a.val k q) (b.val k q) (congrArg (fun w : R ↦ w.val k q) he)
    have he₁ : (z : Q) ^ 2 = a.val := funext fun k ↦ funext (hz k)
    have he₂ : (z : Q) ^ 3 = b.val := funext fun k ↦ funext (hz' k)
    have hi : IsIntegral A z := IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [he₁]; exact a.property)
    exact ⟨⟨z, hi⟩, Subtype.ext he₁, Subtype.ext he₂⟩
  · intro z
    have hu (m : ℕ) (k : ZMod n) : (u^[m] z).val k = z.val (k + m) := by
      induction m generalizing k with
      | zero => simp
      | succ m ih =>
        rw [iterate_succ_apply']
        change (u^[m] z).val (k + 1) = _
        rw [ih, Nat.cast_succ, add_assoc, add_comm (1 : ZMod n)]
    apply Subtype.ext
    funext k
    rw [hu, CharP.cast_eq_zero (ZMod n) n, add_zero]
  · intro x
    apply Subtype.ext
    funext k
    change e ((g ^ (k + 1).val) x) = e ((g ^ k.val) (g x))
    have hmod : (k + 1).val = (k.val + 1)%n := by
      rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hmod, AlgHom.coe_pow, AlgHom.coe_pow,
      (show IsPeriodicPt g n x from hg x).iterate_mod_apply, iterate_succ_apply]

end ScottishTwenty.Envelope
end
