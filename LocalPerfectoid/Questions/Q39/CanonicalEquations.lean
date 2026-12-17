module
public import LocalPerfectoid.Questions.Q39.NilComparison
public import LocalPerfectoid.Questions.Q39.ReducedBound
public import LocalPerfectoid.Questions.Q39.ProjectedEquations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # One list at denominator one in the canonical abstract model -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Change
variable {B C : Type} [CommRing B] [CommRing C]

theorem UnitEquations.finite {R : Subring B} {j : ℕ} (ht : UnitEquations R j) :
    UnitFiniteEquations R j := by
  obtain ⟨w,hw,H⟩ := ht
  refine ⟨w,hw,?_⟩
  intro α _ _ g hg T _ i x hx hc
  obtain ⟨β,hb,hn,l,hl,he⟩ := H g hg
  exact ⟨β,hb,hn,l,hl,fun a ↦ he (i a) (x a) (hx a) (hc a)⟩

theorem UnitEquations.map {R : Subring B} {j : ℕ}
    (ht : UnitEquations R j) (e : B ≃+* C) :
    UnitEquations (R.map e.toRingHom) j := by
  let S := R.map e.toRingHom
  let u : R ≃+* S := R.equivMapOfInjective e.toRingHom e.injective
  have eq (a : S) : R.subtype (u.symm a) = e.symm (S.subtype a) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact congrArg S.subtype (u.apply_symm_apply a)
  obtain ⟨w,hw,H⟩ := ht
  refine ⟨u w,hw.map e.toRingHom,?_⟩
  intro ι _ _ g hg
  have ht' : ideal (R.subtype ∘ (u.symm.toRingHom ∘ g)) = ⊤ := by
    rw [show R.subtype ∘ (u.symm.toRingHom ∘ g) = e.symm.toRingHom ∘ (S.subtype ∘ g)
      from funext (fun a ↦ eq (g a))]
    exact map_ideal_top _ hg
  obtain ⟨κ,hκ,hn,h,hh,he⟩ := H _ ht'
  refine ⟨κ,hκ,hn,u.toRingHom ∘ h,map_ideal_top e.toRingHom hh,?_⟩
  intro i x hx hd
  have hd' : differential (u.symm.toRingHom ∘ g) _ (u.symm.toRingHom ∘ x) = 0 := by
    rw [← Reduction.carry_diff,hd]
    funext t
    exact map_zero _
  obtain ⟨y,hy,he'⟩ := he i _ (map_entries _ hx) hd'
  have eg : u.toRingHom ∘ (u.symm.toRingHom ∘ g) = g := funext (fun _ ↦ u.apply_symm_apply _)
  refine ⟨u.toRingHom ∘ y,?_,fun t ↦ ?_⟩
  · have hy' := map_entries u.toRingHom hy
    rwa [map_combine,eg] at hy'
  rw [← eg,← map_combine,← Reduction.carry_diff]
  rw [Function.comp_apply,he',map_mul,map_mul,map_prod]
  exact congrArg (fun v ↦ u w * ((∏ b, u (h (t b).2)) * v)) (u.apply_symm_apply _)

end ScottishThirtyNine.Charts.Change

namespace ScottishThirtyNine.Charts.Intrinsic

/-- The model and the test are determined by the abstract commutative ring.
There is no quantifier over families of cycles before the auxiliary list. -/
def Simultaneous (B : Type) [CommRing B] (j : ℕ) : Prop :=
  ∃ R : Subring B, Model R ∧ Change.UnitEquations R j

theorem Simultaneous.finite {B : Type} [CommRing B] {j : ℕ} :
    Simultaneous B j → FiniteCriterion B j := by
  rintro ⟨R,hR,h⟩
  exact ⟨R,hR,h.finite⟩

theorem simultaneous_congr {B C : Type} [CommRing B] [CommRing C] (e : B ≃+* C) (j : ℕ) :
    Simultaneous B j ↔ Simultaneous C j := by
  constructor
  · rintro ⟨R,hr,ht⟩
    exact ⟨_,hr.map e,ht.map e⟩
  rintro ⟨R,hr,ht⟩
  exact ⟨_,hr.map e.symm,ht.map e.symm⟩

end ScottishThirtyNine.Charts.Intrinsic

namespace ScottishBook.Question39
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent ScottishThirtyNine.Charts
open ScottishThirtyNine.Charts.Intrinsic

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (q : Disc K r →ₐ[K] B) (hc : Continuous q) (hs : Function.Surjective q)
    [IsHuberRing B] (X : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ X.plus)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

include hc hs in
/-- A single refinement at exponent one works even over the generally
unbounded power-bounded subring of a nonreduced affinoid. -/
theorem radius_power_equations (j : ℕ) :
    KilledThrough X P hP j ↔ Change.UnitEquations (powerBoundedSubring B) j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := Affinoid.radius_strong r q hc hs
  have : IsNoetherianRing B := isNoetherianRing_of_isStronglyNoetherian <| by
    rwa [IsUniformAddGroup.rightUniformSpace_eq]
  let I := nilradical B
  have : IsClosed (I : Set B) := radius_closed r q hc hs _
  obtain ⟨hc',hs'⟩ := quotient_radius r q hc hs I
  have : IsTateRing (B ⧸ I) := IsTateRing.of_normedAlgebra K _
  have : IsReduced (B ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical ⊥)
  have := radius_uniform r _ hc' hs'
  let Y := Pair.powerBounded (B ⧸ I)
  obtain ⟨Q,hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le Y.isRingOfIntegralElements.isOpen
  have hxy := killed_iff_quotient I le_rfl X P hP Y Q hQ
    (radius_sheaf r q hc hs X P hP) (radius_sheaf r _ hc' hs' Y Q hQ) j
  constructor
  · intro h
    exact Reduction.simultaneous_of_quotient I le_rfl
      ((radius_equations r _ hc' hs' Y Q hQ (isOpen_powerBoundedSubring _)
        IsUniform.isBounded_powerBoundedSubring j).mp (hxy.mp h))
  intro h
  have ho := isRingOfIntegralElements_powerBoundedSubring B
  exact (finite_equations X P hP (radius_sheaf r q hc hs X P hP)
    ho.isPowerBounded_of_mem ho.isOpen j).mpr h.finite

include hc hs in
/-- The intrinsic and simultaneous forms of the criterion hold together.
The unique model involves only units in nonfield minimal components.
The auxiliary list works for every cycle in every requested degree. -/
theorem radius_simultaneous (j : ℕ) :
    KilledThrough X P hP j ↔ Simultaneous B j := by
  refine ⟨?_,fun h ↦ (radius_intrinsic_finite r q hc hs X P hP j).mpr h.finite⟩
  intro h
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := Affinoid.radius_strong r q hc hs
  have : IsNoetherianRing B := isNoetherianRing_of_isStronglyNoetherian <| by
    rwa [IsUniformAddGroup.rightUniformSpace_eq]
  obtain ⟨e,he,hp⟩ := Affinoid.exists_isolated_powerBounded B
  have hm := projected_model_of_unitBound e he hp (unitBound_components r q hc hs
    (fun g hg hgs hn _ ↦ radius_unitBound_iff r g hg hgs hn))
  exact ⟨_,hm,equations_projected e he ((radius_power_equations r q hc hs X P hP j).mp h)⟩

include hc hs in
theorem radius_model_equations {R : Subring B} (hR : Model R) (j : ℕ) :
    KilledThrough X P hP j ↔ Change.UnitEquations R j := by
  rw [radius_simultaneous r q hc hs X P hP]
  refine ⟨?_,fun h ↦ ⟨R,hR,h⟩⟩
  rintro ⟨S,hS,h⟩
  rwa [hR.unique hS]

end ScottishBook.Question39
end
