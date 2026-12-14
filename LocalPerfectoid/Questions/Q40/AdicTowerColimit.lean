module
public import LocalPerfectoid.Shared.AdicFibreAtlas
public import LocalPerfectoid.Shared.AdicTowerDensity

/-!
# The approximation ring of an identity tower

The image of a colimit of commutative rings in R is the subring generated
by the images of the objects. Here the objects are sections over affinoid
opens containing the image of the test chart. We check that even their
finite ring combinations come from some factoring open, by intersecting
opens and using naturality. No affinoid-intersection hypothesis is needed.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
  LocalPerfectoid.Fibres CategoryTheory TopologicalSpace Opposite

theorem localPull_res {X Y : PreAdicSpace} (f : Y ⟶ X)
    {U V : Opens X} (h : U ≤ V) (hu : ∀ y, f.base y ∈ U) (hv : ∀ y, f.base y ∈ V)
    (s : X.toRingPresheafedSpace.presheaf.obj (op V)) :
    localPull f U hu (X.toRingPresheafedSpace.presheaf.map (homOfLE h).op s) =
      localPull f V hv s := by
  have he : X.toRingPresheafedSpace.presheaf.map (homOfLE h).op ≫ localPull f U hu =
      localPull f V hv := by
    unfold localPull
    erw [← Category.assoc, (PreAdicSpace.toRingPresheafedSpaceHom f.toHom).c.naturality, Category.assoc]
    change _ ≫ Y.toRingPresheafedSpace.presheaf.map _ ≫
      Y.toRingPresheafedSpace.presheaf.map _ = _
    erw [← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom he s

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
    {X : PreAdicSpace.{0}}
    (f : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ X)

/-- Pullbacks from all affinoid opens containing the image of a chart. -/
def fromAffinoids : Set R :=
  {r | ∃ (V : Opens X) (_ : PreAdicSpace.isAffinoid (X.restrict V.isOpenEmbedding))
      (hf : ∀ y, f.base y ∈ V)
      (s : X.toRingPresheafedSpace.presheaf.obj (op V)),
      sectionsEquiv S Q hQ (localPull f V hf s) = r}

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
    {P : PairOfDefinition A} {Ap : Subring A}
    (hA : ∀ ⦃a : A⦄, a ∈ Ap → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Ap)

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem colimit_subset
    (π : chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ chart P Ap hA hP) :
    (Subring.closure (fromAffinoids S Q hQ π) : Set R) ⊆
      fromOpens hA hP S.isRingOfIntegralElements.isPowerBounded_of_mem hQ π := by
  intro r hr
  let X := chart P Ap hA hP
  let e := sectionsEquiv S Q hQ
  change r ∈ Subring.closure _ at hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨V,_,hv,s,rfl⟩ := hx
    exact ⟨V,hv,s,rfl⟩
  | zero =>
    refine ⟨⊤,fun _ => trivial,0,?_⟩
    change e (localPull π ⊤ _ 0) = 0
    erw [map_zero,map_zero]
  | one =>
    refine ⟨⊤,fun _ => trivial,1,?_⟩
    change e (localPull π ⊤ _ 1) = 1
    erw [map_one,map_one]
  | neg _ _ ih =>
    obtain ⟨V,hv,s,rfl⟩ := ih
    refine ⟨V,hv,-s,?_⟩
    change e (localPull π V hv (-s)) = - e (localPull π V hv s)
    erw [map_neg,map_neg]
  | add _ _ _ _ i j =>
    obtain ⟨U,hu,s,rfl⟩ := i
    obtain ⟨V,hv,t,rfl⟩ := j
    let h : ∀ y, π.base y ∈ U ⊓ V := fun y => ⟨hu y,hv y⟩
    let ρ := X.toRingPresheafedSpace.presheaf
    refine ⟨_,h,ρ.map (homOfLE inf_le_left).op s + ρ.map (homOfLE inf_le_right).op t,?_⟩
    change e (localPull π _ h (_ + _)) = e (localPull π _ hu s) + e (localPull π _ hv t)
    erw [map_add,map_add,localPull_res π inf_le_left h hu,localPull_res π inf_le_right h hv]
  | mul _ _ _ _ i j =>
    obtain ⟨U,hu,s,rfl⟩ := i
    obtain ⟨V,hv,t,rfl⟩ := j
    let h : ∀ y, π.base y ∈ U ⊓ V := fun y => ⟨hu y,hv y⟩
    let ρ := X.toRingPresheafedSpace.presheaf
    refine ⟨_,h,ρ.map (homOfLE inf_le_left).op s * ρ.map (homOfLE inf_le_right).op t,?_⟩
    change e (localPull π _ h (_ * _)) = e (localPull π _ hu s) * e (localPull π _ hv t)
    erw [map_mul,map_mul,localPull_res π inf_le_left h hu,localPull_res π inf_le_right h hv]

end
end LocalPerfectoid.ScottishBook.Tower
