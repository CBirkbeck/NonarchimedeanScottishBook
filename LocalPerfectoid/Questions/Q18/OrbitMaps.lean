module
public import LocalPerfectoid.Questions.Q18.OrbitAlgebra
public import LocalPerfectoid.Questions.Q18.OrbitRetract

/-! # Comparison maps back to the full frame tower -/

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

/-- Contravariant realization of the chosen compatible retractions. -/
def fromOrbit (n : ℕ) : orbitCover x ρ hc n ⟶ cover x ρ hc n :=
  ((equiv x).inverse.map (orbitRetraction ρ hc n)).unop

theorem fromOrbit_natural (i j : ℕ) (h : i ≤ j) :
    orbitRestriction x ρ hc i j h ≫ fromOrbit x ρ hc j =
      fromOrbit x ρ hc i ≫ restriction x ρ hc i j h := by
  have e := congrArg (equiv x).inverse.map (orbitRetraction_natural ρ hc i j h)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact congrArg Quiver.Hom.unop e

theorem fromOrbit_step (n : ℕ) :
    orbitStep x ρ hc n ≫ fromOrbit x ρ hc (n+1) =
      fromOrbit x ρ hc n ≫ fullStep x ρ hc n :=
  fromOrbit_natural x ρ hc n (n+1) (Nat.le_succ n)

theorem fromOrbit_toOrbit (i : ℕ) :
    fromOrbit x ρ hc i ≫ toOrbit x ρ hc i = 𝟙 _ := by
  have e := congrArg (equiv x).inverse.map (orbitRetract ρ hc i)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at e
  exact congrArg Quiver.Hom.unop e

end ScottishEighteen.Frames
end
