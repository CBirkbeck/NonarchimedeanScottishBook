module

public import LocalPerfectoid.Questions.Q18.Orbit
public import Mathlib.CategoryTheory.Galois.ContAction

/-! # Connectedness of the finite monodromy covers -/

public section
namespace ScottishEighteen.Frames
open CategoryTheory Matrix PreGaloisCategory
open scoped FintypeCatDiscrete

variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin d) ℤ_[p]) (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

theorem orbit_transitive (i : ℕ) :
    MulAction.IsPretransitive G (orbit ρ hc i).obj.V where
  exists_smul_eq x y := by
    change H ρ i at x y
    obtain ⟨g, hg⟩ := (y * x⁻¹).property
    have h : onH ρ i g = y * x⁻¹ := Subtype.ext hg
    refine ⟨g, ?_⟩
    change onH ρ i g * x = y
    rw [h, inv_mul_cancel_right]

instance orbit_connected [IsTopologicalGroup G] (i : ℕ) :
    IsConnected (orbit ρ hc i) := by
  let F := (Action.isContinuous FintypeCat.{0} G).ι ⋙ Action.forget _ _
  have : MulAction.IsPretransitive G (orbit ρ hc i).obj.V := orbit_transitive ρ hc i
  refine ⟨not_initial_of_inhabited F (1 : H ρ i), ?_⟩
  intro Y u hm hn
  obtain ⟨y⟩ := (not_initial_iff_fiber_nonempty F Y).mp hn
  have : IsIso (F.map u) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · have : Mono (F.map u) := F.map_mono u
      exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    intro x
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (u.hom.hom y)
      (show (orbit ρ hc i).obj.V from x)
    refine ⟨(Y.obj.ρ g).asHom y, ?_⟩
    change ((Y.obj.ρ g).asHom ≫ u.hom.hom) y = x
    rw [u.hom.comm]
    exact hg
  exact isIso_of_reflects_iso u F

end ScottishEighteen.Frames
