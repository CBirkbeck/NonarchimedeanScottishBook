module
public import LocalPerfectoid.Questions.Q20.Geometric
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # The radical of the orbit trace on a reduced algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function Finset

variable {B : Type} [CommRing B] (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]

/-- At a field point, linear independence of distinct multiplicative
characters detects the coefficients of all translates of the pairing. -/
private lemma field_radical {K : Type} [Field K] (f : B →+* K)
    (hg : IsUnit (Fintype.card G : B)) (x : B)
    (hx : ∀ y, ∑ g : G, g • (y * x) = 0) : f x = 0 := by
  classical
  let v : G → B →* K := fun g ↦ (f.comp (MulSemiringAction.toRingHom G B g)).toMonoidHom
  let S := univ.image v
  let w : (B →* K) → K := fun φ ↦ ∑ g : G, if v g = φ then 1 else 0
  have sum (u : (B →* K) → K) : (∑ φ ∈ S, w φ * u φ) = ∑ g : G, u (v g) := by
    simp only [w, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by simp [S]
  have hz (s : G) (y : B) : ∑ g : G, v g y * v g (s • x) = 0 := by
    have he := congrArg f (hx (s⁻¹ • y))
    rw [map_sum, map_zero, ← Equiv.sum_comp (Equiv.mulRight s)] at he
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) he
    change f (i • y) * f (i • (s • x)) = f ((i * s) • ((s⁻¹ • y) * x))
    rw [mul_smul, MulSemiringAction.smul_mul, smul_inv_smul, MulSemiringAction.smul_mul, map_mul]
  have hzero (s : G) : ∑ φ ∈ S, (w φ * φ (s • x)) • (⇑φ : B → K) = 0 := by
    funext y
    rw [Finset.sum_apply]
    refine Eq.trans (sum_congr rfl fun φ _ ↦ ?_)
      ((sum (fun φ ↦ φ y * φ (s • x))).trans (hz s y))
    exact mul_right_comm (w φ) (φ (s • x)) (φ y) |>.trans
      (mul_assoc (w φ) (φ y) (φ (s • x)))
  have hmul : (∑ φ ∈ S, w φ) * f x = 0 := by
    rw [sum_mul]
    apply sum_eq_zero
    intro φ hφ
    obtain ⟨g, _, rfl⟩ := mem_image.mp hφ
    have h := linearIndependent_iff'.mp (linearIndependent_monoidHom B K)
      S (fun ψ ↦ w ψ * ψ (g⁻¹ • x)) (hzero g⁻¹) (v g) hφ
    change w (v g) * f (g • (g⁻¹ • x)) = 0 at h
    rwa [smul_inv_smul] at h
  have hcard : (∑ φ ∈ S, w φ) = (Fintype.card G : K) := by
    simpa using sum (fun _ ↦ 1)
  rw [hcard, ← map_natCast f] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (hg.map f).ne_zero

/-- The orbit trace pairing on a reduced algebra has zero radical when the
group order is a unit, without any projectivity or finiteness of the algebra. -/
theorem group_radical {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [IsReduced B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    (t : B →ₗ[A] A) (ht : ∀ x, algebraMap A B (t x) = ∑ g : G, g • x)
    (hg : IsUnit (Fintype.card G : B)) (x : B) (hx : ∀ y, t (y * x) = 0) : x = 0 := by
  have hz (y : B) : ∑ g : G, g • (y * x) = 0 := by rw [← ht, hx, map_zero]
  suffices h : x ∈ nilradical B by exact IsReduced.eq_zero x h
  rw [nilradical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro q hq
  have : q.IsPrime := hq
  exact Ideal.algebraMap_residueField_eq_zero.mp
    (field_radical G (algebraMap B q.ResidueField) hg x hz)

end ScottishTwenty.Shell
end
