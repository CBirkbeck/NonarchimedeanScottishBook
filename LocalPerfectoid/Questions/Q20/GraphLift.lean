module
public import TauCeti.RingTheory.Huber.OpenMapping
public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.LinearCombination

/-! # Closed graphs over complete Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti.Huber Function Topology
open scoped ZeroAtInfty

variable {B E : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B]
    [NormedCommRing E]

theorem closed_graph {X : Type} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [T2Space X] [CompleteSpace X] [FirstCountableTopology X] [Module B X] [ContinuousSMul B X]
    (f : B →+* E) (hf : Continuous f) (hi : Injective f) (s : X →+ E)
    (hs : Continuous s) (hsmul : ∀ b x, s (b • x) = f b * s x)
    (hr : ∀ x, s x ∈ Set.range f) :
    ∃ g : X →+ B, Continuous g ∧ ∀ x, f (g x) = s x := by
  let L : Submodule B (X × B) :=
    { carrier := {x | f x.2 = s x.1}
      zero_mem' := (map_zero _).trans (map_zero _).symm
      add_mem' := fun {x y} hx hy ↦ by
        change f (x.2 + y.2) = s (x.1 + y.1)
        rw [map_add, map_add, show f x.2 = _ from hx, show f y.2 = _ from hy]
      smul_mem' := fun b x hx ↦ by
        change f (b * x.2) = s (b • x.1)
        rw [map_mul, hsmul, show f x.2 = _ from hx] }
  have hc : IsClosed (L : Set (X × B)) :=
    isClosed_eq (hf.comp continuous_snd) (hs.comp continuous_fst)
  have : IsUniformAddGroup L := L.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace L := hc.completeSpace_coe
  let p : L →ₗ[B] X := (LinearMap.fst B X B).comp L.subtype
  have hp : Surjective p := by
    intro x
    obtain ⟨b, hb⟩ := hr x
    exact ⟨⟨(x, b), hb⟩, rfl⟩
  have : FirstCountableTopology B := inferInstance
  have : FirstCountableTopology L := inferInstanceAs (FirstCountableTopology (↥(L : Set (X × B))))
  have : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hq : IsQuotientMap p :=
    p.isQuotientMap_of_isTateRing hp (continuous_fst.comp continuous_subtypeVal).continuousAt
  choose u hu using hr
  let g : X →+ B :=
    { toFun := u
      map_zero' := hi (by rw [hu, map_zero, map_zero])
      map_add' := fun x y ↦ hi (by rw [hu, map_add, map_add, hu, hu]) }
  refine ⟨g, hq.continuous_iff.mpr ?_, hu⟩
  have he : (g : X → B) ∘ p = fun z : L ↦ z.val.2 := by
    funext z
    exact hi ((hu (p z)).trans (Eq.symm z.property))
  rw [he]
  exact continuous_snd.comp continuous_subtypeVal

theorem closed_graph_algebra {X : Type} [NormedAddCommGroup X] [CompleteSpace X]
    [Module E X] [ContinuousSMul E X]
    (f : B →+* E) (hf : Continuous f) (hi : Injective f) (s : X →+ E)
    (hs : Continuous s) (hsmul : ∀ b x, s (f b • x) = f b * s x)
    (hr : ∀ x, s x ∈ Set.range f) :
    ∃ g : X →+ B, Continuous g ∧ ∀ x, f (g x) = s x := by
  let : Module B X := Module.compHom X f
  have : ContinuousSMul B X := ⟨(hf.comp continuous_fst).smul continuous_snd⟩
  exact closed_graph f hf hi s hs hsmul hr

variable [CompleteSpace E]

theorem closed_graph_ring (f : B →+* E) (hf : Continuous f) (hi : Injective f)
    (s : E →+ E) (hs : Continuous s) (hsmul : ∀ b x, s (f b * x) = f b * s x)
    (hr : ∀ x, s x ∈ Set.range f) :
    ∃ g : E →+ B, Continuous g ∧ ∀ x, f (g x) = s x :=
  closed_graph_algebra f hf hi s hs hsmul hr

theorem closed_graph_c0 (f : B →+* E) (hf : Continuous f) (hi : Injective f)
    (s : C₀(ℕ, E) →+ E) (hs : Continuous s) (hsmul : ∀ b x, s (f b • x) = f b * s x)
    (hr : ∀ x, s x ∈ Set.range f) :
    ∃ g : C₀(ℕ, E) →+ B, Continuous g ∧ ∀ x, f (g x) = s x :=
  closed_graph_algebra f hf hi s hs hsmul hr

end ScottishTwenty.Ordinary
end
