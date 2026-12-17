module
public import LocalPerfectoid.Questions.Q20.CycloTrace
public import LocalPerfectoid.Questions.Q20.Cover
public import LocalPerfectoid.Questions.Q20.CycloPerfect
public import Mathlib.Data.ZMod.Basic

/-! # The action by cyclotomic conjugation and its fixed ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial Finset

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] (hu : IsUnit (p : A))

private def idx (u : (ZMod p)ˣ) : Fin (p - 1) :=
  ⟨(u : ZMod p).val - 1, by
    have := (u : ZMod p).val_lt
    have := hp.out.one_lt
    omega⟩

private theorem idx_surj : Function.Surjective (idx p) := by
  intro i
  have hv : ((↑(i.val + 1) : ZMod p)).val = i.val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hn : (↑(i.val + 1) : ZMod p) ≠ 0 := ZMod.val_pos.mp (by omega)
  refine ⟨Units.mk0 _ hn, Fin.ext ?_⟩
  change (↑(i.val + 1) : ZMod p).val - 1 = _
  rw [hv, Nat.add_sub_cancel]

private def conjugate (u : (ZMod p)ˣ) := twist p hu (idx p u)

private theorem conjugate_root (u : (ZMod p)ˣ) :
    conjugate p hu u (root p A) = root p A ^ (u : ZMod p).val := by
  rw [conjugate, twist_root]
  exact congrArg (root p A ^ ·) (Nat.sub_add_cancel <| ZMod.val_pos.mpr u.ne_zero)

private theorem conjugate_one : conjugate p hu 1 = AlgHom.id A _ := by
  apply AdjoinRoot.algHom_ext
  change conjugate p hu 1 (root p A) = root p A
  rw [conjugate_root, Units.val_one, ZMod.val_one, pow_one]

private theorem conjugate_mul (u v : (ZMod p)ˣ) :
    conjugate p hu (u * v) = (conjugate p hu u).comp (conjugate p hu v) := by
  apply AdjoinRoot.algHom_ext
  change conjugate p hu (u * v) (root p A) = conjugate p hu u (conjugate p hu v (root p A))
  rw [conjugate_root, conjugate_root, map_pow, conjugate_root, ← pow_mul, Units.val_mul,
    ZMod.val_mul]
  exact (pow_eq_pow_mod _ (pow p A)).symm

@[instance_reducible] private def action : MulSemiringAction (ZMod p)ˣ (Ext p A) where
  smul u x := conjugate p hu u x
  one_smul x := DFunLike.congr_fun (conjugate_one p hu) x
  mul_smul u v x := DFunLike.congr_fun (conjugate_mul p hu u v) x
  smul_zero u := map_zero (conjugate p hu u)
  smul_add u := map_add (conjugate p hu u)
  smul_one u := map_one (conjugate p hu u)
  smul_mul u := map_mul (conjugate p hu u)

include hu in
/-- Tracing the product with the distinguished root gives the negative of any
fixed element. No division by the order of the group is needed. -/
theorem conjugation [TopologicalSpace A]
    [TopologicalSpace (Ext p A)] [IsTopologicalRing (Ext p A)]
    [IsModuleTopology A (Ext p A)] :
    ∃ (_ : MulSemiringAction (ZMod p)ˣ (Ext p A)),
      ContinuousConstSMul (ZMod p)ˣ (Ext p A) ∧ Algebra.IsInvariant A (Ext p A) (ZMod p)ˣ := by
  let := finite p A
  let := action p hu
  refine ⟨this, ⟨fun u ↦ IsModuleTopology.continuous_of_linearMap
    (conjugate p hu u).toLinearMap⟩, ⟨?_⟩⟩
  intro x hx
  have he (i : Fin (p - 1)) : twist p hu i x = x := by
    obtain ⟨u, rfl⟩ := idx_surj p i
    exact hx u
  obtain ⟨a, ha⟩ := scalar p hu (root p A * x)
  have hm := moment p hu 1
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt), pow_one,
    zero_sub, map_neg, map_one] at hm
  simp only [map_mul, he, ← sum_mul, hm, neg_one_mul] at ha
  exact ⟨-a, by rw [map_neg, ← ha, neg_neg]⟩

end ScottishTwenty.Cyclo
end
