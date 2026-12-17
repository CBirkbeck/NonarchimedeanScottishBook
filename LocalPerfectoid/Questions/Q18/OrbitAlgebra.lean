module
public import LocalPerfectoid.Questions.Q18.OrbitCore
public import LocalPerfectoid.Questions.Q18.Orbit

/-! # The finite étale tower of the identity orbit -/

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

/-- Realization of the image of the monodromy representation at level n. -/
def orbitCover (n : ℕ) : CommAlgCat.FiniteEtale.{0} A :=
  ((equiv x).inverse.obj (orbit ρ hc n)).unop

def orbitRestriction (i j : ℕ) (h : i ≤ j) : orbitCover x ρ hc i ⟶ orbitCover x ρ hc j :=
  ((equiv x).inverse.map (orbitTransition ρ hc i j h)).unop

instance orbitRestriction_epi (i j : ℕ) (h : i ≤ j) : Epi (orbitRestriction x ρ hc i j h).op :=
  (equiv x).inverse.map_epi (orbitTransition ρ hc i j h)

abbrev orbitStep (n : ℕ) : orbitCover x ρ hc n ⟶ orbitCover x ρ hc (n+1) :=
  orbitRestriction x ρ hc n (n+1) (Nat.le_succ n)

abbrev fullStep (n : ℕ) : cover x ρ hc n ⟶ cover x ρ hc (n+1) :=
  restriction x ρ hc n (n+1) (Nat.le_succ n)

/-- The actual identification with the finite geometric orbit. -/
def orbitIso (n : ℕ) :
    (equiv x).functor.obj (op (orbitCover x ρ hc n)) ≅ orbit ρ hc n :=
  (equiv x).counitIso.app _

theorem orbitIso_natural (i j : ℕ) (h : i ≤ j) :
    (equiv x).functor.map (orbitRestriction x ρ hc i j h).op ≫ (orbitIso x ρ hc i).hom =
      (orbitIso x ρ hc j).hom ≫ orbitTransition ρ hc i j h :=
  (equiv x).counitIso.hom.naturality _

theorem orbitStep_seq (i j : ℕ) (h : i ≤ j) :
    Successive.seq (orbitStep x ρ hc) i j h = orbitRestriction x ρ hc i j h := by
  induction h with
  | refl =>
    rw [Successive.seq_id,orbitRestriction,orbitTransition_id,CategoryTheory.Functor.map_id]
    rfl
  | @step j h ih =>
    rw [Successive.seq_succ _ h, ih]
    unfold orbitStep orbitRestriction
    rw [← orbitTransition_comp _ _ h (Nat.le_succ j), Functor.map_comp]
    rfl

theorem fullStep_seq (i j : ℕ) (h : i ≤ j) :
    Successive.seq (fullStep x ρ hc) i j h = restriction x ρ hc i j h := by
  induction h with
  | refl =>
    rw [Successive.seq_id,restriction,transition_id,CategoryTheory.Functor.map_id]
    rfl
  | @step j h ih =>
    rw [Successive.seq_succ _ h, ih]
    unfold fullStep restriction
    rw [← transition_comp _ _ h (Nat.le_succ j), Functor.map_comp]
    rfl

/-- Inclusion of the identity orbit, in the contravariant algebra convention. -/
def toOrbit (n : ℕ) : cover x ρ hc n ⟶ orbitCover x ρ hc n :=
  ((equiv x).inverse.map (orbitInclusion ρ hc n)).unop

theorem toOrbit_natural (i j : ℕ) (h : i ≤ j) :
    restriction x ρ hc i j h ≫ toOrbit x ρ hc j =
      toOrbit x ρ hc i ≫ orbitRestriction x ρ hc i j h := by
  have e := congrArg (equiv x).inverse.map (orbitInclusion_natural ρ hc i j h)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact congrArg Quiver.Hom.unop e

theorem toOrbit_step (n : ℕ) :
    fullStep x ρ hc n ≫ toOrbit x ρ hc (n+1) =
      toOrbit x ρ hc n ≫ orbitStep x ρ hc n :=
  toOrbit_natural x ρ hc n (n+1) (Nat.le_succ n)

variable [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] (S : Pair A)

theorem orbitStep_surjective (n : ℕ) :
    Function.Surjective (Affinoid.adicMap S (orbitStep x ρ hc n)).left.hom.base :=
  adicMap_of_epi S (orbitStep x ρ hc n)

theorem fullStep_surjective (n : ℕ) :
    Function.Surjective (Affinoid.adicMap S (fullStep x ρ hc n)).left.hom.base :=
  adicMap_of_epi S (fullStep x ρ hc n)

end ScottishEighteen.Frames
end
