module
public import LocalPerfectoid.Questions.Q20.SolvableCover
public import LocalPerfectoid.Questions.Q20.CharacterMoment

/-! # The affine group of a cyclic module and its action on radical data -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

namespace Radical

@[ext] structure Aff (m : ℕ) where
  u : (ZMod m)ˣ
  v : ZMod m

variable {m : ℕ}

instance : Group (Aff m) where
  one := ⟨1, 0⟩
  mul g h := ⟨g.u * h.u, g.v + g.u.val * h.v⟩
  inv g := ⟨g.u⁻¹, -((g.u⁻¹).val * g.v)⟩
  one_mul g := Aff.ext (one_mul _) (by change 0 + (1 : ZMod m) * g.v = _; simp)
  mul_one g := Aff.ext (mul_one _) (by change g.v + g.u.val * 0 = _; simp)
  mul_assoc g h k := Aff.ext (mul_assoc _ _ _) (by
    change g.v + g.u.val * h.v + (g.u.val * h.u.val) * k.v = g.v + g.u.val * (h.v + h.u.val * k.v)
    rw [mul_add, add_assoc, mul_assoc])
  inv_mul_cancel g := Aff.ext (inv_mul_cancel _) (neg_add_cancel _)

instance [NeZero m] : Finite (Aff m) :=
  Finite.of_injective (fun g : Aff m ↦ (g.u, g.v))
    (fun _ _ h ↦ Aff.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : Group.IsSolvable (Aff m) := by
  let i : Multiplicative (ZMod m) →* Aff m := {
    toFun b := ⟨1, b.toAdd⟩
    map_one' := rfl
    map_mul' b c := Aff.ext (one_mul _).symm (by
      change b.toAdd + c.toAdd = b.toAdd + (1 : ZMod m) * c.toAdd
      rw [one_mul]) }
  let j : Aff m →* (ZMod m)ˣ := {toFun g := g.u, map_one' := rfl, map_mul' _ _ := rfl}
  apply Group.isSolvable_of_ker_le_range i j
  intro g hg
  exact ⟨Multiplicative.ofAdd g.v, Aff.ext (MonoidHom.mem_ker.mp hg).symm rfl⟩

variable [NeZero m] {R : Type} [CommRing R] (z : R) (hz : z ^ m = 1)

def aexp (z : R) (i : ZMod m) : R := z ^ i.val

omit [NeZero m] in
include hz in
theorem aexp_nat (i : ℕ) : aexp z (i : ZMod m) = z ^ i := by
  apply pow_eq_pow_of_modEq _ hz
  rw [ZMod.val_natCast]
  exact Nat.mod_mod _ _

include hz in
theorem aexp_add (i j : ZMod m) : aexp z (i + j) = aexp z i * aexp z j := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add,
    aexp_nat z hz, aexp_nat z hz, aexp_nat z hz, pow_add]

include hz in
theorem aexp_mul (i j : ZMod m) : aexp z (i * j) = aexp z i ^ j.val := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_mul,
    aexp_nat z hz, aexp_nat z hz, pow_mul, ZMod.natCast_zmod_val]

theorem move {L : Type} [Field L] {a b x y : L}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m) (he : x ^ m = y ^ m) :
    ∃ g : Aff m, a ^ g.u.val.val = b ∧ a ^ g.v.val * x = y := by
  obtain ⟨i, hi, hc, hi'⟩ := ha.isPrimitiveRoot_iff.mp hb
  obtain ⟨t, _, ht, ht', _⟩ := Tame.permute hb ha he.symm
  obtain ⟨l, hl, hl'⟩ := ha.eq_pow_of_pow_eq_one ht
  refine ⟨⟨ZMod.unitOfCoprime i hc, l⟩, ?_, ?_⟩
  · change a ^ (i : ZMod m).val = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hi']
  · change a ^ (l : ZMod m).val * x = y
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl, hl', ← ht']

end Radical
end ScottishTwenty.Solvable
end
