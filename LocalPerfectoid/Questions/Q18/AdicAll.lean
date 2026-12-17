module

public import LocalPerfectoid.Questions.Q18.AdicNatural
public import LocalPerfectoid.Questions.Q18.EtaleLift

/-! # The adic tower on the full small analytic étale site -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
    (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)
    (hT : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus) (U : Etale S)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- Projection from the total space gives an actual morphism of the small site
at each finite stage. -/
def projectFamily (v : TotalMaps S t hs hπ U hT) : MorphismFamily S t U := by
  let g (i : ℕ) := comapOfPair (sheafy S (B i)) hT (projection t S hs hπ i)
  refine ⟨fun i ↦ Site.over (v.val ≫ g i) ?_,?_⟩
  · change (_ ≫ _) ≫ (Affinoid.adic S (B i)).hom = _
    rw [adic_hom,Category.assoc]
    unfold g
    rw [← comapOfPair_comp,projection_base]
    exact v.property
  intro i j hij
  apply Site.ext
  change (v.val ≫ g j) ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j))
    (Affinoid.lift S (seq t i j hij)) = v.val ≫ g i
  unfold g
  rw [Category.assoc,← comapOfPair_comp,projection_comp]

theorem unique_project (x : MorphismFamily S t U) :
    ∃! v : TotalMaps S t hs hπ U hT, projectFamily S t hs hπ hT U v = x := by
  let L (i : ℕ) := stageMap S U (B i) (x.val i)
  have hL (i j : ℕ) (h : i ≤ j) :
      L j ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j))
        (Affinoid.lift S (seq t i j h)) = L i :=
    congrArg (stageMap S U (B i)) (x.property i j h)
  obtain ⟨F,hF,huniq⟩ := etale_lift t S hs hπ hT U L hL
  have hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
  have hbase : F ≫ comapOfPair hS hT (totalBase t S hs hπ) = U.obj.hom := by
    rw [← projection_base t S hs hπ 0,comapOfPair_comp hS (sheafy S (B 0)) hT,
      ← Category.assoc,hF]
    exact Over.w (x.val 0).hom
  refine ⟨⟨F,hbase⟩,Subtype.ext (funext fun i ↦ Site.ext (hF i)),?_⟩
  intro v hv
  apply Subtype.ext
  apply huniq
  intro i
  exact congrArg (fun z : MorphismFamily S t U ↦ stageMap S U (B i) (z.val i)) hv

/-- The completed tower represents compatible maps from every étale test. -/
def adicAll : TotalMaps S t hs hπ U hT ≃ MorphismFamily S t U :=
  Equiv.ofBijective (projectFamily S t hs hπ hT U)
    ⟨fun _ _ h ↦ (unique_project S t hs hπ hT U _).unique h rfl,
      fun x ↦ (unique_project S t hs hπ hT U x).exists⟩

theorem adicAll_apply (v : TotalMaps S t hs hπ U hT) (i : ℕ) :
    stageMap S U _ ((adicAll S t hs hπ hT U v).val i) =
      v.val ≫ comapOfPair (sheafy S (B i)) hT (projection t S hs hπ i) := rfl

theorem adicAll_symm_apply (x : MorphismFamily S t U) (i : ℕ) :
    ((adicAll S t hs hπ hT U).symm x).val ≫
      comapOfPair (sheafy S (B i)) hT (projection t S hs hπ i) =
      stageMap S U _ (x.val i) := by
  rw [← adicAll_apply,Equiv.apply_symm_apply]

variable {U} {V : Etale S}

theorem adicAll_natural (u : V ⟶ U) (v : TotalMaps S t hs hπ U hT) :
    adicAll S t hs hπ hT V (TotalMaps.pull u v) =
      MorphismFamily.pull u (adicAll S t hs hπ hT U v) := by
  apply Subtype.ext
  funext i
  apply Site.ext
  exact Category.assoc (Site.adic u) v.val
    (comapOfPair (sheafy S (B i)) hT (projection t S hs hπ i))

theorem adicAll_symm_natural (u : V ⟶ U) (x : MorphismFamily S t U) :
    (adicAll S t hs hπ hT V).symm (MorphismFamily.pull u x) =
      TotalMaps.pull u ((adicAll S t hs hπ hT U).symm x) := by
  apply (adicAll S t hs hπ hT V).injective
  rw [Equiv.apply_symm_apply,adicAll_natural,Equiv.apply_symm_apply]

end ScottishEighteen.Affinoid
end
