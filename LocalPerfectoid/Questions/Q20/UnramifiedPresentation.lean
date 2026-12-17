module
public import LocalPerfectoid.Questions.Q20.OpenQuotient
public import LocalPerfectoid.Questions.Q20.LiftThrough
public import LocalPerfectoid.Questions.Q20.Interpolate
public import LocalPerfectoid.Questions.Q20.TraceLift
public import LocalPerfectoid.Questions.Q20.InterpContinuous
public import LocalPerfectoid.Questions.Q20.MonicBasis
public import LocalPerfectoid.Questions.Q20.JacobianData

/-! # A perfectoid presentation of any finite unramified algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity

open TensorProduct

variable (p : ℕ) [Fact p.Prime] {A D B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [CommRing D] [Algebra A D]
    [Module.Finite A D] [Module.Free A D]
    [CommRing B] [Algebra A B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsModuleTopology A B]

/-- Being a topological quotient requires no completeness or separation
assumption on the target. -/
def Presented (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] [TopologicalSpace B] : Prop :=
  ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
    (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P)
    (_ : T2Space P) (_ : IsPerfectoidTateRing p P) (q : P →+* B), IsOpenQuotientMap q

/-- A perfectoid presentation with a trace operator taking values in the
given finite free cover. -/
def PresentedOver (p : ℕ) [Fact p.Prime] {B D : Type} [CommRing B] [CommRing D]
    [TopologicalSpace B] [TopologicalSpace D] (r : D →+* B) : Prop :=
  ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
    (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P)
    (_ : T2Space P) (_ : IsPerfectoidTateRing p P) (q : P →+* B), IsOpenQuotientMap q ∧
      Interpolated r q

section
variable {S : Type} [CommRing S] [Algebra A S] [Algebra D S] [IsScalarTower A D S]
    (hS : Subintegral (algebraMap D S)) (hs : SwanSeminormal S)

include hS hs in
theorem present_over (q : D →ₐ[A] B) (hq : Surjective q)
    (s : Finset (D × D)) (h : Balanced A s) (h₁ : q (∑ a ∈ s, a.1 * a.2) = 1) :
    letI := moduleTopology A D
    PresentedOver p q.toRingHom := by
  have : Algebra.IsIntegral D S := ⟨hS.integral⟩
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
  have := reduced_of_swan hs
  obtain ⟨τ, ht, hint, he⟩ := trace_lift hS (Laurent.perfectoid_swan (A := A) (p := p))
    (Descent.perfect_residue p)
  let _ := moduleTopology A D
  let _ := IsModuleTopology.isTopologicalAddGroup A D
  let _ := IsTopologicalAddGroup.rightUniformSpace D
  have : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  have : IsModuleTopology A D := ⟨rfl⟩
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing A _
  have : IsTateRing D := IsTateRing.of_isModuleTopology (A := A)
  obtain ⟨hc, ht₂⟩ := (isNaturallyComplete_iff (A := A) (M := D)).mp
    IsNaturallyComplete.of_projective

  obtain ⟨w, hw⟩ := exists_parameter A
  have hp := LocalPerfectoid.ScottishBook.problem20 p A S hs w hw
  let := localize S w hw
  let : UniformSpace S := awayUniformSpace (parameter S w) S
  let : IsUniformAddGroup S := isUniformAddGroup_awayUniformSpace (π := parameter S w)
  let : IsTopologicalRing S := isTopologicalRing_awayTopology (π := parameter S w)
  have H := hasBasis_nhds_zero_awayTopology (π := parameter S w) (A := S)
  let : IsTateRing S := isTateRing_of_hasBasis H
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  have ht' : Continuous τ := interp_continuous hw H τ (hint (powerBoundedSubring A))
  have hL : Continuous (interpolate s τ) := by
    rw [show (interpolate s τ : S → D) = _ from funext (interpolate_apply s τ)]
    apply continuous_finsetSum
    intro a _
    simp only [Algebra.smul_def]
    exact ((continuous_algebraMap A D).comp
      (ht'.comp (continuous_const.mul continuous_id'))).mul continuous_const
  refine ⟨Completion S, _, _, _, _, _, _, _, hp.2, ?_⟩
  apply interpolate_through q.toRingHom
    (IsModuleTopology.isOpenQuotientMap_of_surjective (φ := q.toLinearMap) hq)
    (algebraMap D S) (interp_tower hw H D) (interpolate s τ).toAddMonoidHom hL
  · change q (interpolate s τ 1) = 1
    rw [interpolate_one s τ h ht, h₁]
  · intro d
    have hr := interpolate_mul s τ h d 1
    rw [mul_one] at hr
    exact hr
  · exact interp_product s τ hS he h

include hS hs in
theorem present (q : D →ₐ[A] B) (hq : Surjective q)
    (s : Finset (D × D)) (h : Balanced A s) (h₁ : q (∑ a ∈ s, a.1 * a.2) = 1) :
    Presented p B := by
  obtain ⟨P, _, _, _, _, _, _, _, _, g, hg, _⟩ := present_over p hS hs q hq s h h₁
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, g, hg⟩

end

theorem present_diagonal_over (q : D →ₐ[A] B) (hq : Surjective q) (e : D ⊗[A] D)
    (he : ∀ x : D, (x ⊗ₜ[A] 1) * e = (1 ⊗ₜ[A] x) * e)
    (he' : q (LinearMap.mul' A D e) = 1) :
    letI := moduleTopology A D
    PresentedOver p q.toRingHom := by
  obtain ⟨s, h, hs⟩ := balanced_sum e he
  let S := SwanObject.ring D
  let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact present_over p (S := ↥S) (SwanObject.subintegral D) (SwanObject.swan D)
    q hq s h (by rw [hs]; exact he')

theorem present_diagonal (q : D →ₐ[A] B) (hq : Surjective q) (e : D ⊗[A] D)
    (he : ∀ x : D, (x ⊗ₜ[A] 1) * e = (1 ⊗ₜ[A] x) * e)
    (he' : q (LinearMap.mul' A D e) = 1) : Presented p B := by
  obtain ⟨s, h, hs⟩ := balanced_sum e he
  let S := SwanObject.ring D
  let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact present p (S := ↥S) (SwanObject.subintegral D) (SwanObject.swan D)
    q hq s h (by rw [hs]; exact he')

include A in
/-- Every finite unramified algebra is an open quotient of a complete
perfectoid Tate ring. No projectivity or reducedness is required. -/
theorem unramified_presentation [Module.Finite A B] [Algebra.FormallyUnramified A B] :
    Presented p B := by
  obtain ⟨ι, hι, d, F, q, hd, hF, hq, e, he, he'⟩ := jacobian_data A B
  obtain ⟨hfree, hfin⟩ := groebner F d hd hF
  exact present_diagonal p q hq e he he'

end ScottishTwenty.Ordinary
end
