module
public import LocalPerfectoid.Questions.Q16.OrbitColimit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # The colimit of an involution acting through the cyclic group of order two -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit

open CategoryTheory Limits
variable {C : Type*} [Category* C] {X : C} (s : X ⟶ X) (hs : s ≫ s = 𝟙 _)

local notation "G" => Multiplicative (ZMod 2)
local notation "τ" => (Multiplicative.ofAdd 1 : G)

private theorem two_cases : ∀ g : G, g = 1 ∨ g = τ := by decide

def involutionAction (hs : s ≫ s = 𝟙 _) : G →* End X where
  toFun g := if g = 1 then 1 else End.of s
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    have he : τ ≠ 1 := by decide
    have hm : τ * τ = 1 := by decide
    rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
      simp [hm, he]
    exact congrArg End.of hs.symm

theorem involutionAction_generator : (involutionAction s hs τ).asHom = s := by
  have he : τ ≠ 1 := by decide
  change (if τ = 1 then (1 : End X) else End.of s).asHom = s
  rw [ite_eq_right he]

theorem involution_fixed {Z : C} (f : X ⟶ Z) :
    (∀ g, (involutionAction s hs g).asHom ≫ f = f) ↔ s ≫ f = f := by
  constructor
  · intro h
    rw [← involutionAction_generator s hs]
    exact h _
  · intro h g
    rcases two_cases g with rfl | rfl
    · rw [map_one]; exact Category.id_comp _
    · rw [involutionAction_generator, h]

def involutionCocone [HasCoequalizer s (𝟙 X)] :
    ColimitCocone (SingleObj.functor (involutionAction s hs)) := by
  let q := coequalizer.π s (𝟙 X)
  have hq := (involution_fixed s hs q).mpr
    ((coequalizer.condition s (𝟙 X)).trans (Category.id_comp _))
  refine ⟨_, colim (involutionAction s hs) q hq ?_⟩
  intro Z t ht
  have he := ((involution_fixed s hs t).mp ht).trans (Category.id_comp t).symm
  exact ⟨coequalizer.desc t he, coequalizer.π_desc _ _,
    fun h hh ↦ coequalizer.hom_ext (hh.trans (coequalizer.π_desc t he).symm)⟩

theorem involution_colimit :
    HasColimit (SingleObj.functor (involutionAction s hs)) ↔ HasCoequalizer s (𝟙 X) := by
  constructor
  · intro h
    let ρ := involutionAction s hs
    let F := SingleObj.functor ρ
    let t := colimit.cocone F
    let q : X ⟶ colimit F := t.ι.app (SingleObj.star G)
    have he := ((involution_fixed s hs q).mp (cocone_condition ρ t)).trans (Category.id_comp q).symm
    refine HasColimit.mk ⟨Cofork.ofπ q he, Cofork.IsColimit.mk' _ ?_⟩
    intro a
    have ha := (involution_fixed s hs a.π).mpr (a.condition.trans (Category.id_comp _))
    let b := cocone ρ a.π ha
    have hb : q ≫ colimit.desc F b = a.π := colimit.ι_desc b (SingleObj.star G)
    refine ⟨colimit.desc F b, hb, ?_⟩
    intro m hm
    apply colimit.hom_ext (F := F) (f := m) (f' := colimit.desc F b)
    intro j
    exact hm.trans hb.symm
  · intro h
    exact HasColimit.mk (involutionCocone s hs)

def involutionIso [HasColimit (SingleObj.functor (involutionAction s hs))]
    [HasCoequalizer s (𝟙 X)] :
    colimit (SingleObj.functor (involutionAction s hs)) ≅ coequalizer s (𝟙 X) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (involutionCocone s hs).isColimit

end ScottishSixteen.Support.Orbit
end
