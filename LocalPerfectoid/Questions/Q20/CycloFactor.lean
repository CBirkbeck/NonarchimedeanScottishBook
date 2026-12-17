module
public import LocalPerfectoid.Questions.Q20.CycloBase

/-! # Lifting integral elements to the full Kummer algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [CommRing A]

abbrev Full := AdjoinRoot (X ^ p - 1 : A[X])
abbrev X₀ := AdjoinRoot.root (X ^ p - 1 : A[X])

def project : Full p A →ₐ[A] Ext p A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A (Ext p A)) (root p A) (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, pow, eval₂_one, sub_self])

theorem project_mk (f : A[X]) :
    project p A (AdjoinRoot.mk _ f) = AdjoinRoot.mk _ f := by
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
  have he : project p A (X₀ p A) = root p A := AdjoinRoot.liftAlgHom_root _ _ _ _
  change aeval (project p A (X₀ p A)) f = _
  rw [he]
  exact AdjoinRoot.aeval_eq _

theorem kills {y : Full p A} (hy : project p A y = 0) :
    (X₀ p A - 1) * y = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [project_mk, AdjoinRoot.mk_eq_zero] at hy
  obtain ⟨b, rfl⟩ := hy
  have h : AdjoinRoot.mk (X ^ p - 1) ((X - 1) * cyclotomic p A) = 0 := by
    rw [mul_comm, cyclotomic_prime_mul_X_sub_one, AdjoinRoot.mk_self]
  rw [map_mul (AdjoinRoot.mk _), map_sub, map_one, AdjoinRoot.mk_X] at h
  rw [map_mul, ← mul_assoc, h, zero_mul]

variable {A} {S : Type} [CommRing S] [Algebra S A]

theorem lift_integral (hu : IsUnit (p : A)) (x : Ext p A) (hx : IsIntegral S x) :
    ∃ y : Full p A, project p A y = x ∧ IsIntegral S y := by
  have h : IsUnit (root p A - 1) := isUnit_of_dvd_unit (dvd p A) (by
    rw [← map_natCast (algebraMap A (Ext p A))]; exact hu.map _)
  obtain ⟨b, hb⟩ := h.dvd (a := x)
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective b
  let y := (X₀ p A - 1) * AdjoinRoot.mk (X ^ p - 1) g
  have he : project p A y = x := by
    unfold y
    rw [map_mul, map_sub, map_one, project_mk, hb]
    rw [show project p A (X₀ p A) = root p A from AdjoinRoot.liftAlgHom_root _ _ _ _]
  obtain ⟨f, hf, hx'⟩ := hx
  have hz : project p A (aeval y f) = 0 := by
    change (project p A).restrictScalars S (aeval y f) = 0
    rw [← aeval_algHom_apply, AlgHom.restrictScalars_apply, he, aeval_def, hx']
  refine ⟨y, he, X * f, monic_X.mul hf, ?_⟩
  change aeval y (X * f) = 0
  rw [map_mul, aeval_X]
  unfold y
  rw [mul_right_comm, kills p A hz, zero_mul]

end ScottishTwenty.Cyclo
end
