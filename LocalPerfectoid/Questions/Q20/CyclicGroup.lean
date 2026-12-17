module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.Topology.Algebra.MulAction

/-! # Packaging a continuous periodic endomorphism as a finite action -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function

variable {A P : Type} [CommRing A] [CommRing P] [Algebra A P] [TopologicalSpace P]
    {n : ℕ} [NeZero n] (u : P →+* P) (hu : ∀ x, u^[n] x = x)
local notation "G" => Multiplicative (ZMod n)

@[instance_reducible] def rotation (h : ∀ x, u^[n] x = x) : MulSemiringAction G P where
  smul s x := (u ^ s.toAdd.val) x
  one_smul x := by
    change (u ^ (0 : ZMod n).val) x = x
    rw [ZMod.val_zero, pow_zero]; rfl
  mul_smul s t x := by
    change (u ^ (s.toAdd + t.toAdd).val) x = (u ^ s.toAdd.val) ((u ^ t.toAdd.val) x)
    have hmod : (s.toAdd + t.toAdd).val = (s.toAdd.val + t.toAdd.val)%n := by
      rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hmod, RingHom.coe_pow, (show IsPeriodicPt u n x from h x).iterate_mod_apply,
      iterate_add_apply]
    rfl
  smul_zero s := map_zero (u ^ s.toAdd.val)
  smul_add s := map_add (u ^ s.toAdd.val)
  smul_one s := map_one (u ^ s.toAdd.val)
  smul_mul s := map_mul (u ^ s.toAdd.val)

include hu in
theorem action (hc : Continuous u) (hj : ∀ a, u (algebraMap A P a) = algebraMap A P a)
    (hf : ∀ z, u z = z → ∃ a : A, z = algebraMap A P a) :
    ∃ (_ : MulSemiringAction G P), ContinuousConstSMul G P ∧
      SMulCommClass G A P ∧ Algebra.IsInvariant A P G := by
  let z := rotation u hu
  refine ⟨z, ⟨fun s ↦ hc.iterate s.toAdd.val⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro s a x
    rw [Algebra.smul_def, Algebra.smul_def]
    change (u ^ s.toAdd.val) _ = _ * (u ^ s.toAdd.val) x
    rw [map_mul, RingHom.coe_pow, iterate_fixed (hj a)]
  · intro z hz
    obtain ⟨a, ha⟩ := hf z (by
      have h := hz (Multiplicative.ofAdd ((1 : ℕ) : ZMod n))
      change (u ^ ((1 : ℕ) : ZMod n).val) z = z at h
      rw [ZMod.val_natCast, RingHom.coe_pow,
        (show IsPeriodicPt u n z from hu z).iterate_mod_apply] at h
      exact h)
    exact ⟨a, ha.symm⟩

end ScottishTwenty.Envelope
end
