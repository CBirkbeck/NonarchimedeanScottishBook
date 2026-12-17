module

public import LocalPerfectoid.Questions.Q39.Torsion
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
import TauCeti.Topology.Sheaves.Presheaf

/-! # Sections and two-open covers with the maximal plus ring -/

@[expose] public section
noncomputable section

namespace ScottishTwentySeven

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
  CategoryTheory TopologicalSpace Opposite ScottishThirtyNine.Charts
  ScottishThirtyNine.Charts.Integral

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
  [IsTateRing A] [IsStablyUniform A] (P : PairOfDefinition A)

local notation "R" => powerBoundedSubring A
local notation "X" => spa R

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] [IsStablyUniform A] in
theorem pb : ∀ ⦃a : A⦄, a ∈ R → IsPowerBounded a := fun _ ↦ mem_powerBoundedSubring.mp

abbrev sec (U : Opens X) : CommRingCat := (sections P R).obj (op U)

abbrev plus (U : Opens X) : Subring (sec P U) :=
  presentationLimitPlusSubring pb P.le_powerBoundedSubring U

abbrev res {U V : Opens X} (h : U ≤ V) : sec P V →+* sec P U :=
  ((sections P R).map (homOfLE h).op).hom

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem sheaf : (sections P R).IsSheaf := by
  rw [sections, presentationLimitPresheafInCommRingCat_def]
  exact Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
    (presentationLimitPresheaf P R ⋙ TopCommRingCat.isCompleteSeparated.ι)
    (forget₂ TopCommRingCat CommRingCat)
    (Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
      (presentationLimitPresheaf P R) TopCommRingCat.isCompleteSeparated.ι
      (isSheaf_presentationLimitPresheaf_of_isStablyUniform P P.le_powerBoundedSubring pb))

/-- Ordinary first cohomology of the integral structure sheaf. -/
abbrev H1 := Integral.H pb P.le_powerBoundedSubring (sheaf P) 1

theorem glue (U V : Opens X) (hu : U ⊔ V = ⊤) (x : sec P U) (y : sec P V)
    (hxy : res P inf_le_left x = res P inf_le_right y) :
    ∃ a : A, scalar P U a = x ∧ scalar P V a = y := by
  obtain ⟨z, ⟨hx, hy⟩, -⟩ := TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup
    (T := TopCat.of X) (sheaf P) x y hxy
  let i := homOfLE (le_top : U ⊔ V ≤ ⊤)
  have hi : IsIso i := (show i = eqToHom hu from Subsingleton.elim _ _) ▸
    (inferInstance : IsIso (eqToHom hu))
  have := Global.global_iso P R pb
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (Global.globalMap P R ≫ (sections P R).map i.op)).2 z
  rw [← ha, CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp] at hx hy
  exact ⟨a, hx, hy⟩

omit [IsStablyUniform A] in
theorem scalar_plus_iff (U : Opens X) (a : A) :
    scalar P U a ∈ plus P U ↔ ∀ v : X, v ∈ U → v.val.toValuativeRel.vle a 1 := by
  rw [plus, mem_presentationLimitPlusSubring_iff]
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  rw [← comap_presentationLimitGlobalGerm P R pb P.le_powerBoundedSubring v,
    comap_vle, map_one, presentationLimitGlobalGerm_def]
  unfold scalar sections
  rw [TopCat.Presheaf.germ_res_apply']
  rfl

omit [IsStablyUniform A] in
theorem plus_of_cover (U V : Opens X) (hu : U ⊔ V = ⊤) (a : A)
    (hx : scalar P U a ∈ plus P U) (hy : scalar P V a ∈ plus P V) :
    a ∈ R := by
  refine (isRingOfIntegralElements_powerBoundedSubring A).mem_of_forall_vle_one fun v hv ↦ ?_
  let w : X := ⟨v, hv⟩
  have hw : w ∈ U ⊔ V := hu.symm ▸ Opens.mem_top w
  rcases hw with hw | hw
  · exact (scalar_plus_iff P U a).mp hx w hw
  · exact (scalar_plus_iff P V a).mp hy w hw

end ScottishTwentySeven
end
