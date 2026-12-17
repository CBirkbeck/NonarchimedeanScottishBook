module

public import LocalPerfectoid.Questions.Q39.Charts
public import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! # The augmented Čech differential on the chart rings -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

/-- Degree-zero description using the Rees algebra of the power ideal. -/
def reesEquiv (t : Fin k → α) :
    HomogeneousLocalization.Away (reesAlgebra.grade (ideal f ^ k))
      (reesAlgebra.monomialDegreeOne (den_mem f t)) ≃ₐ[R] chart f t :=
  reesAlgebra.awayEquivAffineBlowup (Loc f t) (den_mem f t)

theorem split (t : Fin (k + 1) → α) (i : Fin (k + 1)) :
    den f t = f (t i) * den f (t ∘ i.succAbove) :=
  Fin.prod_univ_succAbove (fun j ↦ f (t j)) i

/-- Restriction on ambient localizations, omitting slot i. -/
def face (t : Fin (k + 1) → α) (i : Fin (k + 1)) :
    Loc f (t ∘ i.succAbove) →+* Loc f t :=
  Away.lift _ (Away.isUnit_of_dvd (den f t) (S := Loc f t)
    (r := den f (t ∘ i.succAbove)) (dvd_of_mul_left_eq _ (split f t i).symm))

theorem face_map (t : Fin (k + 1) → α) (i : Fin (k + 1)) (a : R) :
    face f t i (algebraMap R _ a) = algebraMap R (Loc f t) a :=
  Away.lift_eq _ _ _

theorem face_spec (m : ℕ) (t : Fin (k + 1) → α) (i : Fin (k + 1))
    {z : Loc f (t ∘ i.succAbove)} {a : R}
    (h : algebraMap R _ (den f (t ∘ i.succAbove)) ^ m * z = algebraMap R _ a) :
    algebraMap R (Loc f t) (den f t) ^ m * face f t i z =
      algebraMap R (Loc f t) (f (t i) ^ m * a) := by
  have he := congrArg (face f t i) h
  rw [map_mul, map_pow, face_map, face_map] at he
  rw [congrArg (algebraMap R (Loc f t)) (split f t i), map_mul, mul_pow, mul_assoc, he, map_mul,
    map_pow]

theorem face_regular (t : Fin (k + 1) → α) (i : Fin (k + 1))
    {z : Loc f (t ∘ i.succAbove)} (hz : z ∈ chart f (t ∘ i.succAbove)) :
    face f t i z ∈ chart f t := by
  obtain ⟨m, a, ha, h⟩ := (Ideal.mem_affineBlowup_iff (den_mem f _)).mp hz
  refine (Ideal.mem_affineBlowup_iff (den_mem f t)).mpr
    ⟨m, _, ?_, face_spec f m t i h⟩
  rw [pow_succ', mul_pow]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (show f (t i) ∈ ideal f from Ideal.subset_span
    ⟨t i, rfl⟩) m) ha

def delta (z : Sections f k) : Sections f (k + 1) :=
  fun t ↦ ∑ i : Fin (k + 1), (-1 : Loc f t) ^ i.val * face f t i (z (t ∘ i.succAbove))

theorem regular_delta {z : Sections f k} (hz : Regular f z) : Regular f (delta f z) := by
  intro t
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
    (face_regular f t i (hz _))

theorem delta_fraction (m : ℕ) (x : Cochains R α k) :
    delta f (fraction f m x) = fraction f m (differential (fun i ↦ f i ^ m) _ x) := by
  symm
  refine (eq_iff ..).mpr (fun t ↦ ?_)
  rw [delta, differential_apply, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, face_spec f m t i (spec f m x _), mul_assoc]
  simp only [map_mul, map_pow, map_neg, map_one]

@[simp] theorem fraction_zero (m : ℕ) : fraction f m (0 : Cochains R α k) = 0 := by
  funext t
  simp [fraction]

theorem delta_squared [Finite α] {z : Sections f k} (hz : Regular f z) :
    delta f (delta f z) = 0 := by
  obtain ⟨m, x, _, rfl⟩ := (regular_iff f z).mp hz
  rw [delta_fraction, delta_fraction, differential_squared, fraction_zero]

end ScottishThirtyNine.Charts
end
