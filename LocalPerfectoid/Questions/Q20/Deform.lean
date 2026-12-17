module
public import LocalPerfectoid.Questions.Q20.DeformScale

/-! # Deforming a monic polynomial to a regular element over a split perfectoid extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology AddMonoidAlgebra UniformSpace
open LocalPerfectoid.PerfectPoly
open scoped Pointwise

attribute [local instance] intAlg away uniformSpace isUniformAddGroup isTopologicalRing isTateRing

namespace Deform

def augmentation (A : Type) [CommRing A] : Multiplicative ℚ≥0 →* A where
  toFun m := if m.toAdd = 0 then 1 else 0
  map_one' := ite_eq_left rfl
  map_mul' m n := by
    change (if m.toAdd + n.toAdd = 0 then (1 : A) else 0) = _
    simp only [add_eq_zero_iff_of_nonneg (show 0 ≤ m.toAdd from zero_le)
      (show 0 ≤ n.toAdd from zero_le)]
    by_cases hm : m.toAdd = 0 <;> by_cases hn : n.toAdd = 0 <;> simp [hm, hn]

theorem aug_bounded (A : Type) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] (m : Multiplicative ℚ≥0) :
    IsPowerBounded (augmentation A m) := by
  apply mem_powerBoundedSubring.mp
  change (if m.toAdd = 0 then (1 : A) else 0) ∈ powerBoundedSubring A
  split
  · exact (powerBoundedSubring A).one_mem
  · exact (powerBoundedSubring A).zero_mem

theorem nsmul_bijective (p : ℕ) [hp : Fact p.Prime] :
    Function.Bijective (fun x : ℚ≥0 ↦ p • x) := by
  have h : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp only [nsmul_eq_mul]
  exact ⟨mul_right_injective₀ h, fun x ↦ ⟨x / p, mul_div_cancel₀ _ h⟩⟩

end Deform

/-- Any monic polynomial takes a regular value on a split perfectoid extension
at a parameter which specializes to zero. -/
theorem deform {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A] (H : Polynomial A) (hH : H.Monic) :
    ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : IsPerfectoidTateRing p R) (i : A →+* R) (e : R →+* A) (t : R),
      Continuous i ∧ Continuous e ∧ e.comp i = RingHom.id A ∧ e t = 0 ∧
        IsRegular (Polynomial.eval₂ i t H) := by
  have := IsPerfectoidTateRing.isUniform (R := A) p
  have hperfect := perfectoid A ℚ≥0 p (Deform.nsmul_bijective p)
  obtain ⟨e, he, heA, heY⟩ := evaluation (RingHom.id A) continuous_id
    (Deform.augmentation A) (Deform.aug_bounded A)
  let j := singleZeroRingHom (R := A) (M := ℚ≥0)
  let Y := single (1 : ℚ≥0) (1 : A)
  let w := j (param A : A)
  have hw : IsPseudoUniformizer w := (param_pseudo A).map (continuous_scalar A ℚ≥0)
  obtain ⟨P, hP⟩ := (exists_pairOfDefinition_ringOfDefinition_eq_iff (inc A ℚ≥0).range).mpr
    ⟨isOpen_range_algebraMap_of_hasBasis (basis_pow A ℚ≥0),
      isBounded_range_algebraMap_of_hasBasis (basis_pow A ℚ≥0)⟩
  have hw' : w ∈ P.ringOfDefinition := by
    rw [hP]
    exact ⟨singleZeroRingHom (param A), inc_s A _ _⟩
  have hY : ∀ x, Y ^ H.natDegree * x ∈ P.ringOfDefinition → x ∈ P.ringOfDefinition := by
    rw [hP]
    intro x hx
    apply (integral_iff A _ x).mpr
    intro m
    have h := (integral_iff A _ _).mp hx (H.natDegree • (1 : ℚ≥0) + m)
    unfold Y at h
    rwa [single_pow, one_pow, coeff_single_mul_add, one_mul] at h
  obtain ⟨u, hu⟩ := Deform.scaled_regular j Y H hH P hw hw' hY
  let k : A[ℚ≥0] →+* Completion A[ℚ≥0] := Completion.coeRingHom
  refine ⟨Completion A[ℚ≥0], _, _, _, _, _, _, _, hperfect, k.comp j, e, k (u * Y),
    Completion.continuous_coeRingHom.comp (continuous_scalar A ℚ≥0),
    he, RingHom.ext (fun a ↦ heA a), ?_, ?_⟩
  · have h : e (k Y) = 0 := by
      refine (heY 1).trans ?_
      change (if (1 : ℚ≥0) = 0 then (1 : A) else 0) = 0
      exact ite_eq_right one_ne_zero
    rw [map_mul, map_mul, h, mul_zero]
  · change IsRegular (k (Polynomial.eval₂ j (u * Y) H)) at hu
    rw [Polynomial.hom_eval₂] at hu
    exact hu

end ScottishTwenty.Image
end
