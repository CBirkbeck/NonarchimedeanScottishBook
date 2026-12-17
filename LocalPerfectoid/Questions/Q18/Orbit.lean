module

public import LocalPerfectoid.Questions.Q18.FrameSet

/-! # The monodromy orbit in the full frame system -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames
open CategoryTheory Matrix Topology Filter
open scoped FintypeCatDiscrete

variable {p d : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    (ρ : G →* GL (Fin d) ℤ_[p])

/-- The orbit of the identity frame is the finite monodromy image. -/
abbrev H (i : ℕ) : Subgroup (BasisSet p d i) := ((reduce p d i).comp ρ).range

def onH (i : ℕ) : G →* H ρ i := ((reduce p d i).comp ρ).rangeRestrict

def projectH (i j : ℕ) (h : i ≤ j) : H ρ j →* H ρ i :=
  ((project p d i j h).comp (H ρ j).subtype).codRestrict _ (by
    rintro ⟨_, g, rfl⟩
    exact ⟨g, (project_reduce h (ρ g)).symm⟩)

theorem projectH_onH {i j : ℕ} (h : i ≤ j) (g : G) :
    projectH ρ i j h (onH ρ j g) = onH ρ i g :=
  Subtype.ext (project_reduce h (ρ g))

theorem projectH_surjective {i j : ℕ} (h : i ≤ j) :
    Function.Surjective (projectH ρ i j h) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨onH ρ j g, projectH_onH ρ h g⟩

def imageAction (n : ℕ) : Action FintypeCat.{0} G := by
  letI := MulAction.compHom (H ρ n) (onH ρ n)
  exact Action.FintypeCat.ofMulAction G (FintypeCat.of (H ρ n))

variable [TopologicalSpace G] (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

/-- The connected frame system. -/
def orbit (hc : ∀ i j, Continuous (fun g ↦ ρ g i j)) (n : ℕ) : ContAction FintypeCat.{0} G := by
  refine ⟨imageAction ρ n, ?_⟩
  let Y : TopCat := (forget₂ _ TopCat).obj (imageAction ρ n)
  apply (Action.isContinuous_def _).mpr
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, b⟩
  have h₂ : ∀ᶠ y : G × Y in 𝓝 (g, b), y.2 = b := by
    have : DiscreteTopology Y := ⟨rfl⟩
    have hs : Tendsto Prod.snd (𝓝 ((g, b) : G × Y)) (𝓝 (b : Y)) := continuous_snd.continuousAt
    exact hs.eventually (show ∀ᶠ y : Y in 𝓝 (b : Y), y = b from
      (isOpen_discrete ({b} : Set Y)).mem_nhds (Set.mem_singleton b))
  have h₁ : ∀ᶠ y : G × Y in 𝓝 (g, b), reduce p d n (ρ y.1) = reduce p d n (ρ g) :=
    (show Tendsto Prod.fst (𝓝 ((g, b) : G × Y)) (𝓝 g) from
      continuous_fst.continuousAt).eventually (locally_constant ρ hc n g)
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁, h₂] with y hy he
  rw [he]
  exact congrArg (fun x : H ρ n ↦ x * (show H ρ n from b))
    (show onH ρ n g = onH ρ n y.1 from Subtype.ext hy.symm)

def orbitTransition (i j : ℕ) (h : i ≤ j) : orbit ρ hc j ⟶ orbit ρ hc i := by
  refine ObjectProperty.homMk (Action.Hom.mk (FintypeCat.homMk (projectH ρ i j h)) ?_)
  intro g
  apply FintypeCat.hom_ext
  intro b
  change H ρ j at b
  change projectH ρ i j h (onH ρ j g * b) = onH ρ i g * projectH ρ i j h b
  rw [map_mul, projectH_onH]

theorem orbitTransition_id (i : ℕ) : orbitTransition ρ hc i i le_rfl = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro b
  change H ρ i at b
  obtain ⟨_, g, rfl⟩ := b
  exact projectH_onH ρ le_rfl g

theorem orbitTransition_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    orbitTransition ρ hc j k h' ≫ orbitTransition ρ hc i j h =
      orbitTransition ρ hc i k (h.trans h') := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro b
  change H ρ k at b
  obtain ⟨_, g, rfl⟩ := b
  change projectH ρ i j h (projectH ρ j k h' (onH ρ k g)) =
    projectH ρ i k (h.trans h') (onH ρ k g)
  rw [projectH_onH, projectH_onH, projectH_onH]

instance orbitTransition_epi (i j : ℕ) (h : i ≤ j) : Epi (orbitTransition ρ hc i j h) := by
  constructor
  intro Z f g he
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro b
  obtain ⟨a, ha⟩ := projectH_surjective ρ h b
  have eq : (orbitTransition ρ hc i j h).hom.hom a = b := ha
  rw [← eq]
  exact congrArg (fun m ↦ m.hom.hom a) he

def orbitInclusion (i : ℕ) : orbit ρ hc i ⟶ action ρ hc i :=
  ObjectProperty.homMk (Action.Hom.mk (FintypeCat.homMk (H ρ i).subtype) (fun _ ↦ rfl))

theorem orbitInclusion_natural (i j : ℕ) (h : i ≤ j) :
    orbitInclusion ρ hc j ≫ transition ρ hc i j h =
      orbitTransition ρ hc i j h ≫ orbitInclusion ρ hc i := rfl

end ScottishEighteen.Frames
end
