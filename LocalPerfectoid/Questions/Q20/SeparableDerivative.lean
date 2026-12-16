module
public import LocalPerfectoid.Questions.Q20.NonsplitCritical

/-! # The separable derivative criterion for Swan completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000



variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
local notation "S" => powerBoundedSubring A


/-- The derivative may define a nonsplit finite étale critical locus.
There is no condition on its critical values, or on a splitting group of F. -/
theorem of_separable_derivative {F : (S)[X]} (hF : F.Monic)
    (hu : IsUnit F.derivative.leadingCoeff) (hs : F.derivative.Separable)
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (F.map (algebraMap (S) A))) := (hF.map _).finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot (F.map (algebraMap (S) A))) := by
  let H := hu.unit⁻¹ • F.derivative
  have hH : H.Monic := monic_of_isUnit_leadingCoeff_inv_smul hu
  have he : F.derivative = C F.derivative.leadingCoeff * H := by
    rw [C_mul',←hu.unit_spec,←Units.smul_def]
    exact (smul_inv_smul hu.unit F.derivative).symm
  have hsep : H.Separable := hs.of_dvd (he ▸ dvd_mul_left _ _)
  exact of_power p hF hH hsep hu hp.out.one_lt (by rw [pow_one];exact he) w hw

end ScottishTwenty.Critical
end
