module

public import LocalPerfectoid.Questions.Q40.NodeChain
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Finiteness of the transition maps without a flatness assumption. -/

@[expose] public section
noncomputable section
namespace ScottishForty.Node

variable {R : Type} [CommRing R] (p : ℕ)

theorem finite_of_coordinates (hp : 0 < p) {A : Type}
    [CommRing A] [Algebra R A] {t : R} (f : A →ₐ[R] Ring t)
    (hx : x t ^ p ∈ f.range) (hy : y t ^ p ∈ f.range) : f.toRingHom.Finite := by
  have hf : f.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap R A)
    have he : f.toRingHom.comp (algebraMap R A) = algebraMap R (Ring t) :=
      RingHom.ext (fun a ↦ f.commutes a)
    rw [he, RingHom.finiteType_algebraMap]
    infer_instance
  refine RingHom.IsIntegral.to_finite ?_ hf
  let := f.toRingHom.toAlgebra
  have h (z : Ring t) (hz : z ∈ f.range) : IsIntegral A z := by
    obtain ⟨u, hu⟩ := (AlgHom.mem_range _).mp hz
    subst z
    exact isIntegral_algebraMap
  intro z
  change IsIntegral A z
  induction z using branch_induction with
  | hadd a b ha hb => exact ha.add hb
  | hsmul r a ha =>
    rw [Algebra.smul_def r a]
    exact (h _ (f.range.algebraMap_mem r)).mul ha
  | hx n => exact (IsIntegral.of_pow hp (h _ hx)).pow n
  | hy n => exact (IsIntegral.of_pow hp (h _ hy)).pow n

variable (q u : ℕ → R) (d : ∀ i : ℕ, q i = u i * q (i + 1) ^ p)

theorem step_finite (hp : 0 < p) (i : ℕ) (hu : IsUnit (u i)) :
    (step p q u d i).toRingHom.Finite := by
  apply finite_of_coordinates p hp
  · obtain ⟨v, hv⟩ := hu
    rw [AlgHom.mem_range]
    refine ⟨algebraMap R (Stage q i) (↑v⁻¹ : R) * x (q i), ?_⟩
    rw [map_mul, AlgHom.commutes, step_x, ← mul_assoc, ← map_mul, ← hv,
      Units.inv_mul, map_one, one_mul]
  · exact (AlgHom.mem_range _).mpr ⟨y (q i), step_y p q u d i⟩

theorem finite (hp : 0 < p) (hu : ∀ i, IsUnit (u i)) (i j : ℕ) (h : i ≤ j) :
    (transition p q u d i j h).Finite := by
  induction h with
  | refl =>
    unfold transition
    rw [chain_id]
    exact RingHom.Finite.id _
  | step h ih =>
    unfold transition
    rw [chain_succ p q u d h]
    exact (step_finite p q u d hp _ (hu _)).comp ih

end ScottishForty.Node
end
