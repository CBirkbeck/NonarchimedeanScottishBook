module
public import LocalPerfectoid.Questions.Q20.CycloFactor
public import LocalPerfectoid.Questions.Q20.EtaleLattice

/-! # The integral lattice of the prime cyclotomic algebra is perfectoid -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "E" => Ext p A
local notation "D" => Full p A

theorem integral [Nontrivial A] (hu : IsUnit (p : A)) : IsIntegralPerfectoid p (plus A E) := by
  have : Algebra.Etale A (E) := etale_adjoinRoot_cyclotomic hu
  apply lattice_perfectoid
  let b : PowerBasis A (D) :=
    AdjoinRoot.powerBasis' (show (X ^ p - 1 : A[X]).Monic from
      monic_X_pow_sub (by rw [degree_one]; exact WithBot.coe_pos.mpr hp.out.pos))
  have hd : b.dim = p := by
    rw [show b.dim = (X ^ p - 1 : A[X]).natDegree from AdjoinRoot.powerBasis'_dim _]
    simpa using (natDegree_X_pow_sub_C (R := A) (n := p) 1)
  have hb : b.gen ^ p = algebraMap A (D) ((1 : Sˣ).val : A) := by
    have h := AdjoinRoot.mk_self (f := (X ^ p - 1 : A[X]))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h
    change (X₀ p A) ^ p = algebraMap A (D) 1
    rw [map_one]
    exact sub_eq_zero.mp h
  let f := (project p A).restrictScalars (S)
  let q : plus A (D) →ₐ[S] plus A (E) :=
    (f.comp (plus A (D)).val).codRestrict (plus A (E)) fun x ↦
      (show IsIntegral (S) x.val from x.property).map (project p A)
  intro x
  obtain ⟨y, hy, hi⟩ := lift_integral p hu x.val (show IsIntegral (S) x.val from x.property)
  let z : plus A (D) := ⟨y, hi⟩
  have hz : q z = x := Subtype.ext hy
  obtain ⟨a, ha⟩ := Kummer.frobenius_plus hu (1 : Sˣ) b hd hb z
  have ht := map_dvd q ha
  rw [map_natCast, map_sub, hz, map_pow] at ht
  exact ⟨_, ht⟩

end ScottishTwenty.Cyclo
end
