module
public import LocalPerfectoid.Questions.Q20.RegionModel

/-! # Canonical restrictions from domain containment -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree ScottishNine.Branch CategoryTheory Filter Topology
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] [IsTateRing A] {P : PairOfDefinition A}

section

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    {U V : Set (spa (powerBoundedSubring A))} {i : A →+* B} {j : A →+* C}

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem Model.induced (m : Model U i) (n : Model V j)
    (W : Set (spa (powerBoundedSubring B)))
    (hw : ∀ y, y ∈ W ↔ pull m.cont y ∈ V)
    (k : B →+* C) (hk : Continuous k) (e : k.comp i = j) : Model W k := by
  subst j
  refine ⟨hk,fun y ↦ (hw _).mpr ?_,?_⟩
  · rw [←pull_comp]; exact n.image y
  intro R _ _ _ _ _ _ _ ρ hc hr
  obtain ⟨f,⟨hf,he⟩,huniq⟩ := n.extend R (ρ.comp i) (hc.comp m.cont)
    (fun y ↦ by rw [pull_comp m.cont hc]; exact (hw _).mp (hr y))
  have hh := m.extend R (ρ.comp i) (hc.comp m.cont)
    (fun y ↦ by rw [pull_comp m.cont hc]; exact m.image _)
  refine ⟨f,⟨hf,hh.unique ⟨hf.comp hk,by rw [RingHom.comp_assoc,he]⟩ ⟨hc,rfl⟩⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  exact huniq g ⟨hg,by rw [←RingHom.comp_assoc,hg']⟩

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem Model.comparison (m : Model U i) (n : Model V j) (h : V ⊆ U) :
    ∃! k : B →+* C, Continuous k ∧ k.comp i = j :=
  m.extend C j n.cont fun y ↦ h (n.image y)

end

abbrev region (p : P.Presentation) := domain (powerBoundedSubring A) p

variable {p q r : P.Presentation}

/-- The unique continuous restriction extending the map on coefficients. -/
def res (h : region q ⊆ region p) : sections p →+* sections q :=
  ((model p).comparison (model q) h).choose

theorem res_cont (h : region q ⊆ region p) : Continuous (res h) :=
  ((model p).comparison (model q) h).choose_spec.1.1

theorem res_sectionMap (h : region q ⊆ region p) :
    (res h).comp (sectionMap p) = sectionMap q :=
  ((model p).comparison (model q) h).choose_spec.1.2

theorem res_apply (h : region q ⊆ region p) (x : A) :
    (res h) (sectionMap p x) = sectionMap q x :=
  DFunLike.congr_fun (res_sectionMap h) x

theorem res_comp (h : region q ⊆ region p) (g : region r ⊆ region q) :
    (res g).comp (res h) = res (g.trans h) :=
  ((model p).comparison (model r) (g.trans h)).choose_spec.2 _
    ⟨(res_cont g).comp (res_cont h),by rw [RingHom.comp_assoc,res_sectionMap,res_sectionMap]⟩

theorem res_model (h : region q ⊆ region p) (W : Set (spa (powerBoundedSubring (sections p))))
    (hw : ∀ y, y ∈ W ↔ pull (sectionMap_continuous p) y ∈ region q) : Model W (res h) :=
  (model p).induced (model q) W hw _ (res_cont h) (res_sectionMap h)

end ScottishTwenty.Shell.Regions
end
