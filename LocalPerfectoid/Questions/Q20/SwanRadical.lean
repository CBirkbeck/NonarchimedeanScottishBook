module
public import LocalPerfectoid.Questions.Q20.SwanObject
public import LocalPerfectoid.Questions.Q20.SwanCyclo
public import LocalPerfectoid.Questions.Q20.FibreAction
public import LocalPerfectoid.Questions.Q20.Radical

/-! # Perfectoid uniform completion of the seminormalization of a radical equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Cyclo

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

/-- All the hypotheses on the larger algebra can be tested on reduced fibres
of the radical equation. It need not be monogenic or finite. -/
theorem perfectoid_subintegral_radical (hu : IsUnit (p:A)) (hs : SwanSeminormal B)
    {a : A} {j : AdjoinRoot (X^p-C a) →ₐ[A] B} (h : Subintegral j.toRingHom)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  cases subsingleton_or_nontrivial B with
  | inl hB =>
    apply (completion_iff_mod_p w hw hu).mpr
    exact fun _ ↦ ⟨0,0,Subtype.ext (Subsingleton.elim _ _)⟩
  | inr hB =>
    have : Nontrivial A := (algebraMap A B).domain_nontrivial
    let E := Ext p A
    let D := Ext p B
    have := Cyclo.finite p A
    have : Module.Free A E :=
      Module.Free.of_basis (AdjoinRoot.powerBasis' (cyclotomic.monic p A)).basis
    let _ := moduleTopology A E
    let _ := IsModuleTopology.isTopologicalAddGroup A E
    let _ := IsTopologicalAddGroup.rightUniformSpace E
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    have : IsModuleTopology A E := ⟨rfl⟩
    have : IsTopologicalRing E := IsModuleTopology.isTopologicalRing A _
    have : IsTateRing E := IsTateRing.of_isModuleTopology (A := A)
    obtain ⟨hc,ht⟩ := (isNaturallyComplete_iff (A := A) (M := E)).mp
      IsNaturallyComplete.of_projective
    have := tate p hu
    let := baseAlgebra (A := A) (B := B) p
    let := baseTower (A := A) (B := B) p
    have := Cyclo.finite p B
    have : Algebra.IsIntegral A D := Algebra.IsIntegral.trans B
    have : Algebra.IsIntegral E D := Algebra.IsIntegral.tower_top A
    have : Nontrivial E := (Cyclo.injective p A).nontrivial
    have hu' : IsUnit (p:E) := by rw [← map_natCast (algebraMap A E)];exact hu.map _
    have hu'' : IsUnit (p:B) := by rw [← map_natCast (algebraMap A B)];exact hu.map _
    have hr := isUnit_of_dvd_unit (Cyclo.dvd p A) hu'
    have hsD := swan p hu'' hs
    have hx := base_swanMap p h.swanMap
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at hx
    obtain ⟨t,ht⟩ := hx
    obtain ⟨hint,hi,g,_,_,hg,hf,_⟩ :=
      Kummer.cyclic (pow p A) hr (algebraMap A E a)
    obtain ⟨hi',v,hv,hf',_⟩ := ht.cyclic hsD
      (Laurent.perfectoid_swan (p := p)) hu' hi g hg hf
    obtain ⟨e,he⟩ := exists_parameter E
    exact from_extension hu (plus_eq p hu D)
      (Cyclo.perfectoid hu' hsD hi' v hv hf' e he) w hw

namespace SwanObject

/-- The actual seminormalization of the full radical algebra. The original
algebra may have nilpotents, including when the radicand vanishes. -/
theorem perfectoid_radical (hu : IsUnit (p:A)) (a : A)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    let R := AdjoinRoot (X^p-C a)
    let S := ring R
    let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
    let : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Module.Finite A R := (monic_X_pow_sub_C a hp.out.ne_zero).finite_adjoinRoot
    let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
    PerfectoidCompletion S w p hw := by
  intro R S alg tower fin inte
  exact perfectoid_subintegral_radical (B := ↥S) hu (swan R) (j := IsScalarTower.toAlgHom A R S)
    (subintegral R) w hw

end SwanObject
end ScottishTwenty
end
