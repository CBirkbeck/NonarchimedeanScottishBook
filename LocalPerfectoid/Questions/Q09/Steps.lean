module

public import LocalPerfectoid.Questions.Q09.Coordinates
public import LocalPerfectoid.Questions.Q09.LaurentDescent

/-! # Iterated one-variable graph quotients -/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open TauCeti TauCeti.Huber Topology Laurent

variable {R : Type} [CommRing R] {A : Type} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A]

abbrev equation (φ : R →+* A) (g f : R) : Disc A := c (φ g) * t - c (φ f)
abbrev nextMap (φ : R →+* A) (g f : R) : R →+* Mod (equation φ g f) :=
  (Laurent.π _).comp (c.comp φ)

/-- At each stage take the actual topological quotient by one graph equation.
Require strictness of the relation and uniformity at every stage. -/
def Steps (g : R) : List R → {A : Type} → [CommRing A] → [TopologicalSpace A] →
    [IsTopologicalRing A] → [IsTateRing A] → (R →+* A) → Prop
  | [], _, _, _, _, _, _ => True
  | f :: fs, A, _, _, _, _, φ =>
    IsClosedEmbedding (fun z : Disc A ↦ equation φ g f * z) ∧
    IsUniform (Mod (equation φ g f)) ∧ Steps g fs (nextMap φ g f)

end ScottishNine.Branch
end
