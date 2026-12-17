module

public import LocalPerfectoid.Questions.Q25.GaussField
public import LocalPerfectoid.Questions.Q25.GaussDescent
public import LocalPerfectoid.Questions.Q25.SylowStep

/-! # The Kummer step suffices for the incomplete Gauss fraction fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open TauCeti.MvPowerSeries UniformSpace

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (n : ℕ)

local notation "G" => GaussFractionField (Fin n) C (fun _ ↦ 1)

/-- Completion of the unit-radius Gauss field in n variables. -/
abbrev GaussComplete := Completion G

instance instNontriviallyNormedFieldGaussComplete :
    NontriviallyNormedField (GaussComplete C n) where
  non_trivial := by
    obtain ⟨c, hc⟩ := NontriviallyNormedField.non_trivial (α := C)
    exact ⟨(algebraMap C G c : G), by rwa [Completion.norm_coe, norm_algebraMap']⟩

variable {C} [IsAlgClosed C] [CharZero C] {p : ℕ} [Fact p.Prime]

theorem gauss_of_kummer (hp : ‖(p : C)‖ < 1)
    (H : ∀ n : ℕ, KummerStep (GaussComplete C n) p) : GaussStable C := by
  intro n
  let G₀ := GaussFractionField (Fin n) C (fun _ ↦ 1)
  have : CharZero G₀ := charZero_of_injective_algebraMap (algebraMap C G₀).injective
  have hd : DenseRange (algebraMap G₀ (GaussComplete C n)) := Completion.denseRange_coe
  exact descend_orthonormal hd ((H n).orthonormal hp (gauss_scalar n))

end ScottishTwentyFive.Eventual.Stable
end
