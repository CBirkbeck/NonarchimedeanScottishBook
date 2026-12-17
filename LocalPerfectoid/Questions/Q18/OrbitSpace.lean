module
public import LocalPerfectoid.Questions.Q18.OrbitAlgebra
public import LocalPerfectoid.Questions.Q18.OrbitConnected

/-! # Connectedness of the realized orbit tower -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames

open TauCeti CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.Huber FiniteEtaleScheme Matrix Affinoid
open scoped FintypeCatDiscrete

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

theorem orbitCover_connected (n : ℕ) :
    ConnectedSpace (PrimeSpectrum (orbitCover x ρ hc n).obj) :=
  connected_of_equiv x _ _ (orbitIso x ρ hc n) ⟨(1 : H ρ n)⟩
    (orbit_transitive ρ hc n).exists_smul_eq

variable [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] (S : Pair A)

/-- The identity orbit gives a connected adic cover at each level. -/
theorem orbitAdic_connected (n : ℕ) :
    ConnectedSpace (Affinoid.adic S (orbitCover x ρ hc n)).left.obj := by
  have := orbitCover_connected x ρ hc n
  exact Site.connected_standard x S (orbitCover x ρ hc n)

theorem orbitAdic_surjective (n : ℕ) :
    Function.Surjective (Affinoid.adic S (orbitCover x ρ hc n)).hom.hom.base := by
  have := orbitCover_connected x ρ hc n
  exact Site.standard_surjective S (orbitCover x ρ hc n)

end ScottishEighteen.Frames
end
