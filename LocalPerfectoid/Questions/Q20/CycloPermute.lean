module
public import LocalPerfectoid.Questions.Q20.CycloBase
public import LocalPerfectoid.Questions.Q20.SolvableCover
public import Mathlib.Data.ZMod.Basic

/-! # The cyclotomic conjugation action with arbitrary p-torsion

This adapts CycloTrace and CycloAction. Multiplication permutes residue
classes, so no regularity is required for the geometric sums.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical.Cyclotomic
open Polynomial Finset Cyclo

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A]

lemma permute_sum (n : ℕ) : (∑ i ∈ range p, (root p A ^ n) ^ i) =
    if p ∣ n then (p : Ext p A) else 0 := by
  split
  · rename_i hn
    obtain ⟨m, rfl⟩ := hn
    simp [pow_mul, Cyclo.pow]
  · rename_i hn
    let v : Fin p → Fin p := fun i ↦ ⟨(n * i.val)%p, Nat.mod_lt _ hp.out.pos⟩
    have hv : Function.Injective v := by
      intro i j e
      have h : ((n * i.val : ℕ) : ZMod p) = ((n * j.val : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_zmod_val (↑(n * i.val) : ZMod p),
          ← ZMod.natCast_zmod_val (↑(n * j.val) : ZMod p), ZMod.val_natCast, ZMod.val_natCast]
        exact congrArg (fun x : Fin p ↦ (x.val : ZMod p)) e
      rw [Nat.cast_mul, Nat.cast_mul] at h
      have h' := mul_left_cancel₀ (show (n : ZMod p) ≠ 0 by
        simpa only [Ne, ZMod.natCast_eq_zero_iff] using hn) h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
        congrArg ZMod.val h'
    rw [← Cyclo.sum_zero p A, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_bijective v ⟨hv, Finite.surjective_of_injective hv⟩
    intro i
    rw [← pow_mul]
    exact pow_eq_pow_mod _ (Cyclo.pow p A)

def twist (i : Fin (p - 1)) : Ext p A →ₐ[A] Ext p A :=
  AdjoinRoot.liftAlgHom (cyclotomic p A) (Algebra.ofId A (Ext p A)) (root p A ^ (i.val + 1)) (by
    change aeval (root p A ^ (i.val + 1)) (cyclotomic p A) = 0
    have he := congrArg (aeval (root p A ^ (i.val + 1))) (cyclotomic_prime A p)
    rw [he, map_sum]
    simp only [map_pow, aeval_X]
    exact (permute_sum p (A := A) _).trans
      (ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))))

theorem twist_root (i : Fin (p - 1)) :
    twist p (A := A) i (root p A) = root p A ^ (i.val + 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma moment (n : ℕ) :
    (∑ i, twist p (A := A) i (root p A ^ n)) = algebraMap A (Ext p A)
      ((if p ∣ n then (p : A) else 0) - 1) := by
  have hh : (∑ i : Fin (p - 1), (root p A ^ n) ^ (i.val + 1)) + 1 =
      ∑ i ∈ range p, (root p A ^ n) ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (root p A ^ n) ^ (i + 1)),
      ← pow_zero (root p A ^ n), ← sum_range_succ', Nat.sub_add_cancel hp.out.pos]
  have he (i : Fin (p - 1)) : twist p (A := A) i (root p A ^ n) = (root p A ^ n) ^ (i.val + 1) := by
    rw [map_pow, twist_root, ← pow_mul, Nat.mul_comm, pow_mul]
  simp only [he]
  rw [map_sub, map_one, eq_sub_iff_add_eq, hh, permute_sum p (A := A)]
  split <;> simp

lemma scalar (x : Ext p A) : ∃ a, (∑ i, twist p (A := A) i x) = algebraMap A (Ext p A) a := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [← AdjoinRoot.aeval_eq]
    change ∃ a, (∑ i, twist p (A := A) i (aeval (root p A) f)) = algebraMap A (Ext p A) a
    induction f using Polynomial.induction_on' with
    | add f h hf hh =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hh
      exact ⟨a + b, by simp only [map_add, sum_add_distrib, ha, hb]⟩
    | monomial n a =>
      refine ⟨a * ((if p ∣ n then (p : A) else 0) - 1), ?_⟩
      simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        AlgHom.commutes, ← mul_sum]
      rw [← moment p (A := A) n]
      simp only [map_pow]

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

private def conjugate (u : (ZMod p)ˣ) := twist p (A := A) (idx p u)

private theorem conjugate_root (u : (ZMod p)ˣ) :
    conjugate p (A := A) u (root p A) = root p A ^ (u : ZMod p).val := by
  rw [conjugate, twist_root]
  exact congrArg (root p A ^ ·) (Nat.sub_add_cancel <| ZMod.val_pos.mpr u.ne_zero)

private theorem conjugate_one : conjugate p (A := A) 1 = AlgHom.id A _ := by
  apply AdjoinRoot.algHom_ext
  change conjugate p (A := A) 1 (root p A) = root p A
  rw [conjugate_root, Units.val_one, ZMod.val_one, pow_one]

private theorem conjugate_mul (u v : (ZMod p)ˣ) :
    conjugate p (A := A) (u * v) = (conjugate p (A := A) u).comp (conjugate p (A := A) v) := by
  apply AdjoinRoot.algHom_ext
  change conjugate p (A := A) (u * v) (root p A) = conjugate p (A := A) u
    (conjugate p (A := A) v (root p A))
  rw [conjugate_root, conjugate_root, map_pow, conjugate_root, ← pow_mul, Units.val_mul,
    ZMod.val_mul]
  exact (pow_eq_pow_mod _ (pow p A)).symm

@[instance_reducible] private def action : MulSemiringAction (ZMod p)ˣ (Ext p A) where
  smul u x := conjugate p (A := A) u x
  one_smul x := DFunLike.congr_fun (conjugate_one p (A := A)) x
  mul_smul u v x := DFunLike.congr_fun (conjugate_mul p (A := A) u v) x
  smul_zero u := map_zero (conjugate p (A := A) u)
  smul_add u := map_add (conjugate p (A := A) u)
  smul_one u := map_one (conjugate p (A := A) u)
  smul_mul u := map_mul (conjugate p (A := A) u)

theorem action_exists :
    ∃ (_ : MulSemiringAction (ZMod p)ˣ (Ext p A)),
      SMulCommClass (ZMod p)ˣ A (Ext p A) ∧ Algebra.IsInvariant A (Ext p A) (ZMod p)ˣ := by
  let := action p (A := A)
  refine ⟨this, ⟨fun u a z ↦ map_smul (conjugate p (A := A) u) a z⟩, ⟨?_⟩⟩
  intro x hx
  have he (i : Fin (p - 1)) : twist p (A := A) i x = x := by
    obtain ⟨u, rfl⟩ := idx_surj p i
    exact hx u
  obtain ⟨a, ha⟩ := scalar p (A := A) (root p A * x)
  have hm := moment p (A := A) 1
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt), pow_one,
    zero_sub, map_neg, map_one] at hm
  simp only [map_mul, he, ← sum_mul, hm, neg_one_mul] at ha
  exact ⟨-a, by rw [map_neg, ← ha, neg_neg]⟩

end ScottishTwenty.Vertical.Cyclotomic
end
