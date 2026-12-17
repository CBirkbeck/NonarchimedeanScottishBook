module

public import LocalPerfectoid.Questions.Q25.ClosureCriterion
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty

/-! # Scalar extension of a strict presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (C : Type) [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] (n : ℕ)

local notation "T" => Disc.Tate (Fin n) K
local notation "U" => Disc.Tate (Fin n) C

/-- Coefficient extension on the ambient polydisc. -/
def change : T →+* U :=
  restrictedLift (φ := (algebraMap C U).comp (algebraMap K C))
    ((continuous_algebraMap C U).comp (continuous_algebraMap K C))
    (fun i : Fin n ↦ isPowerBounded_X (R := C) i)

omit [CompleteSpace K] in
theorem change_scalar (x : K) :
    change C n (algebraMap K T x) = algebraMap C U (algebraMap K C x) :=
  restrictedLift_algebraMap _ _ _

omit [CompleteSpace K] in
theorem continuous_change : Continuous (change (K := K) C n) :=
  continuous_restrictedLift _ _

omit [CompleteSpace K] in
theorem change_coord (i : Fin n) :
    change C n (⟨X i, isRestricted_X _ i⟩ : T) = (⟨X i, isRestricted_X _ i⟩ : U) :=
  restrictedLift_X _ _ _

variable {C n} {D : Type} [NormedCommRing D] [NormedAlgebra C D]
    [IsUltrametricDist D] [CompleteSpace D] [Algebra K D] [IsScalarTower K C D]

omit [CompleteSpace K] in
theorem tate_lift (u : ↥T →ₐ[K] D) (hu : Continuous u) :
    ∃ v : ↥U →ₐ[C] D, ∀ t, v (change C n t) = u t := by
  let := IsTateRing.of_normedAlgebra K T
  have hx (i : Fin n) : IsPowerBounded (u (⟨X i, isRestricted_X _ i⟩ : T)) :=
    (isPowerBounded_X (R := K) i).map_of_isTateRing (f := u.toRingHom) hu.continuousAt
  let v := restrictedLift (φ := algebraMap C D) (continuous_algebraMap C D) hx
  let v' : ↥U →ₐ[C] D := { v with commutes' := restrictedLift_algebraMap _ _ }
  refine ⟨v', ?_⟩
  have h : v.comp (change C n) = u.toRingHom := by
    refine isRestricted_subring_ringHom_ext_of_continuous
      ((continuous_restrictedLift _ _).comp (continuous_change C n)) hu ?_ ?_
    · intro x
      change v (change C n (algebraMap K T x)) = u (algebraMap K T x)
      unfold v
      rw [change_scalar, u.commutes, restrictedLift_algebraMap, ← IsScalarTower.algebraMap_apply]
    · intro i
      unfold v
      rw [RingHom.comp_apply, change_coord, restrictedLift_X]
      rfl
  exact DFunLike.congr_fun h

variable {A B : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [NormedCommRing B] [NormedAlgebra C B] [IsUltrametricDist B]
    [CompleteSpace B] [Algebra K B] [IsScalarTower K C B]
    (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hπ : Surjective π) (τ : ↥(Disc.Tate (Fin n) C) →ₐ[C] B)
      (hτ : Surjective τ)
    (hj : RingHom.ker τ.toRingHom = Ideal.map (change C n) (RingHom.ker π.toRingHom))

include hπ hτ hj in
/-- The induced map to the geometric affinoid is continuous by open mapping. -/
theorem structure_map : ∃ q : A →ₐ[K] B, Continuous q ∧ ∀ t, q (π t) = τ (change C n t) := by
  have hA : IsAffinoidAlgebra K A := (isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩
  let u : ↥T →ₐ[K] B :=
    { τ.toRingHom.comp (change C n) with
      commutes' := fun x ↦ by
        change τ (change C n (algebraMap K T x)) = algebraMap K B x
        rw [change_scalar, τ.commutes, ← IsScalarTower.algebraMap_apply] }
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker u.toRingHom := by
    intro t ht
    have h := Ideal.mem_map_of_mem (change C n) ht
    rw [← hj] at h
    exact h
  let q := AlgHom.liftOfSurjective π hπ u hker
  have he (t : T) : q (π t) = τ (change C n t) :=
    AlgHom.liftOfSurjective_apply π hπ u hker t
  refine ⟨q, ?_, he⟩
  have := (isAffinoidAlgebra_tate (K := K) (σ := Fin n)).isNoetherianRing
  let l : T →L[K] A := ⟨π.toLinearMap, hA.continuous_algHom π⟩
  have hl : Topology.IsQuotientMap π :=
    (l.isOpenMap hπ).isQuotientMap (hA.continuous_algHom π) hπ
  rw [hl.continuous_iff, show q ∘ π = τ ∘ change C n from funext he]
  have := (isAffinoidAlgebra_tate (K := C) (σ := Fin n)).isNoetherianRing
  have hB : IsAffinoidAlgebra C B := (isAffinoidAlgebra_iff _ _).mpr ⟨n, τ, hτ⟩
  exact (hB.continuous_algHom τ).comp (continuous_change C n)

variable (q : A →ₐ[K] B) (he : ∀ t, q (π t) = τ (change C n t))

omit [IsUltrametricDist B] [CompleteSpace B] [IsScalarTower K C B] in
include hπ hτ hj he in
theorem scalar_lift (u : A →ₐ[K] D) (hu : Continuous u) :
    ∃ v : B →ₐ[C] D, ∀ a, v (q a) = u a := by
  have hA : IsAffinoidAlgebra K A := (isAffinoidAlgebra_iff _ _).mpr ⟨n, π, hπ⟩
  have := (isAffinoidAlgebra_tate (K := K) (σ := Fin n)).isNoetherianRing
  obtain ⟨w, hw⟩ := tate_lift (C := C) (u.comp π) (hu.comp (hA.continuous_algHom π))
  have h : RingHom.ker τ.toRingHom ≤ RingHom.ker w.toRingHom := by
    rw [hj, Ideal.map_le_iff_le_comap]
    intro t ht
    change w (change C n t) = 0
    rw [hw, AlgHom.comp_apply, show π t = 0 from ht, map_zero]
  refine ⟨AlgHom.liftOfSurjective τ hτ w h, fun a ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hπ a
  rw [he, AlgHom.liftOfSurjective_apply, hw, AlgHom.comp_apply]

omit [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [IsScalarTower K C B] in
include hτ he in
theorem generated (S : Subring B) (hs : IsClosed (S : Set B)) (ha : ∀ x, q x ∈ S)
    (hc : ∀ c : C, algebraMap C B c ∈ S) : S = ⊤ := by
  have := (isAffinoidAlgebra_tate (K := C) (σ := Fin n)).isNoetherianRing
  have hB : IsAffinoidAlgebra C B := (isAffinoidAlgebra_iff _ _).mpr ⟨n, τ, hτ⟩
  let j := polynomialToRestricted (R := C) (fun _ : Fin n ↦ 1)
  have hsub : Set.range j ⊆ τ ⁻¹' (S : Set B) := by
    rintro _ ⟨P, rfl⟩
    change τ (j P) ∈ S
    induction P using MvPolynomial.induction_on with
    | C c => rw [← MvPolynomial.algebraMap_eq, j.commutes, τ.commutes]; exact hc c
    | add P Q hP hQ => rw [map_add, map_add]; exact S.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul, map_mul]
      apply S.mul_mem hP
      have hh := ha (π (⟨X i, isRestricted_X _ i⟩ : T))
      rw [he, change_coord] at hh
      unfold j
      rw [polynomialToRestricted_X]
      exact hh
  apply top_unique
  intro b _
  obtain ⟨u, rfl⟩ := hτ b
  exact closure_minimal hsub (hs.preimage (hB.continuous_algHom τ))
    (denseRange_polynomialToRestricted u)

end ScottishTwentyFive.Eventual.Geometric
end
