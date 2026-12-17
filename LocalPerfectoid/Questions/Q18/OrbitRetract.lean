module

public import LocalPerfectoid.Questions.Q18.Orbit
public import LocalPerfectoid.Questions.Q18.Coset

/-! # The identity orbit is a retract of the full frame tower -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames
open CategoryTheory Matrix
open scoped FintypeCatDiscrete

variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G] (ρ : G →* GL (Fin d) ℤ_[p])

theorem splitStep (n : ℕ) (r : CosetRetraction (H ρ n)) :
    ∃ s : CosetRetraction (H ρ (n + 1)), ∀ x,
      projectH ρ n (n + 1) (Nat.le_succ _) (s.toH x) =
        r.toH (project p d n (n + 1) (Nat.le_succ _) x) :=
  CosetRetraction.step _ _ (projectH_surjective ρ (Nat.le_succ n)) (fun _ ↦ rfl) r

/-- Choose compatible coset coordinates recursively. -/
def orbitCoordinates : ∀ n, CosetRetraction (H ρ n) :=
  Nat.rec (CosetRetraction.basic (H ρ 0)) (fun n r ↦ (splitStep ρ n r).choose)

variable [TopologicalSpace G] (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

def orbitRetraction (i : ℕ) : action ρ hc i ⟶ orbit ρ hc i := by
  refine ObjectProperty.homMk
    (Action.Hom.mk (FintypeCat.homMk (orbitCoordinates ρ i).toH) ?_)
  intro g
  apply FintypeCat.hom_ext
  intro b
  exact (orbitCoordinates ρ i).equivariant (onH ρ i g) b

theorem orbitRetraction_step (n : ℕ) :
    orbitRetraction ρ hc (n + 1) ≫ orbitTransition ρ hc n (n + 1) (Nat.le_succ _) =
      transition ρ hc n (n + 1) (Nat.le_succ _) ≫ orbitRetraction ρ hc n := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  exact (splitStep ρ n (orbitCoordinates ρ n)).choose_spec

theorem orbitRetraction_natural (i j : ℕ) (h : i ≤ j) :
    orbitRetraction ρ hc j ≫ orbitTransition ρ hc i j h =
      transition ρ hc i j h ≫ orbitRetraction ρ hc i := by
  induction h with
  | refl => rw [orbitTransition_id, transition_id, Category.comp_id, Category.id_comp]
  | @step j h ih =>
    rw [← orbitTransition_comp ρ hc h (Nat.le_succ j),
      ← transition_comp ρ hc h (Nat.le_succ j), ← Category.assoc, orbitRetraction_step,
      Category.assoc, ih, Category.assoc]

theorem orbitRetract (i : ℕ) :
    orbitInclusion ρ hc i ≫ orbitRetraction ρ hc i = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  exact (orbitCoordinates ρ i).fixes

theorem orbitRetraction_one (i : ℕ) :
    (orbitRetraction ρ hc i).hom.hom (1 : BasisSet p d i) = (1 : H ρ i) :=
  (orbitCoordinates ρ i).fixes 1

end ScottishEighteen.Frames
end
