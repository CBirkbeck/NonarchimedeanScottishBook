module
public import LocalPerfectoid.Questions.Q18.PairPullback
public import LocalPerfectoid.Questions.Q18.PairFrames

/-! # Restriction to finite étale pairs from the small analytic étale site -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.PairSite
open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory AlgebraicGeometry Opposite

def etaleObjects (X : AdicSpace.{0}) : ObjectProperty (Over X) :=
  fun U ↦ AdicSpace.IsEtaleLocalDescription U.hom

abbrev Etale (X : AdicSpace.{0}) := (etaleObjects X).FullSubcategory

def points (X : AdicSpace.{0}) : Etale X ⥤ Type where
  obj U := U.obj.left.obj
  map f := TypeCat.ofHom f.hom.left.hom.base
  map_id U := by ext y; exact PreAdicSpace.id_base_apply _ _
  map_comp f g := by ext y; exact PreAdicSpace.comp_base_apply _ _ _

abbrev smallSite (X : AdicSpace.{0}) : GrothendieckTopology (Etale X) :=
  (Types.jointlySurjectivePrecoverage.comap (points X)).toGrothendieck

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (S : Pair A) (hS : SheafyStages S)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2

abbrev base := ofPair S (baseSheaf S hS)

theorem finite (U : Objects A) : AdicSpace.IsFiniteEtale ((realize S hS).obj U).hom :=
  isFiniteEtale_comapOfPair _ _ _ (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _)

abbrev inclusion : Objects A ⥤ Etale (base S hS) :=
  (etaleObjects _).lift (realize S hS)
    (fun U ↦ IsEtaleLocalDescription.of_isFiniteEtale (finite S hS U))

theorem over_square {X Y Z : Objects A} (f : X ⟶ Z) (g : Y ⟶ Z)
    {U : Etale (base S hS)} (a : U ⟶ (inclusion S hS).obj X) (b : U ⟶ (inclusion S hS).obj Y)
    (e : a ≫ (inclusion S hS).map f = b ≫ (inclusion S hS).map g) :
    ∃ (W : Objects A) (p : W ⟶ X) (q : W ⟶ Y) (c : U ⟶ (inclusion S hS).obj W),
      p ≫ f = q ≫ g ∧ c ≫ (inclusion S hS).map p = a ∧ c ≫ (inclusion S hS).map q = b := by
  obtain ⟨W, p, q, hw, hp⟩ := ambient S hS f g
  let F := realize S hS
  have h : a.hom.left ≫ (F.map f).left = b.hom.left ≫ (F.map g).left :=
    congrArg (fun k ↦ k.hom.left) e
  let l := hp.lift a.hom.left b.hom.left h
  have h₁ : l ≫ (F.map p).left = a.hom.left := hp.lift_fst _ _ _
  have h₂ : l ≫ (F.map q).left = b.hom.left := hp.lift_snd _ _ _
  have he : l ≫ (F.obj W).hom = U.obj.hom := by
    rw [← Over.w (F.map p), ← Category.assoc, h₁]
    exact Over.w a.hom
  let c : U ⟶ (inclusion S hS).obj W := ObjectProperty.homMk (Over.homMk l he)
  exact ⟨W, p, q, c, hw, InducedCategory.hom_ext (Over.OverMorphism.ext h₁),
    InducedCategory.hom_ext (Over.OverMorphism.ext h₂)⟩

theorem compatible : CompatiblePreserving.{1} (smallSite (base S hS)) (inclusion S hS) := by
  constructor
  intro L Z T z hz Y₁ Y₂ U a b f g hf hg h
  obtain ⟨W, p, q, c, hw, h₁, h₂⟩ := over_square S hS f g a b h
  rw [← h₁, ← h₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply,
    types_comp_apply]
  exact congrArg (L.obj.map c.op) (hz p q hf hg hw)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]

theorem covering : CoverPreserving (site x) (smallSite (base S hS)) (inclusion S hS) where
  cover_preserve {X R} h := by
    obtain ⟨I, Y, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Sieve.ofArrows, ← Sieve.generate_map_eq_functorPushforward, Presieve.map_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    refine (Affinoid.joint_congr (ofPairHomeomorph _ (chartSheaf S hS X.unop)).toEquiv
      (fun i ↦ (ofPairHomeomorph _ (chartSheaf S hS (Y i).unop)).toEquiv)
      _ _ ?_).mpr ((cover_iff x S f).mp h)
    intro i y
    exact ofPairHomeomorph_comapOfPair_apply _ _ (Affinoid.lift S (f i).unop) y

instance continuous_inclusion :
    (inclusion S hS).IsContinuous (site x) (smallSite (base S hS)) :=
  Functor.isContinuous_of_coverPreserving (compatible S hS) (covering S hS x)

/-- No sheafification is needed for the restriction to finite étale pairs. -/
def restrictSheaves {D : Type*} [Category* D] :
    Sheaf (smallSite (base S hS)) D ⥤ Sheaf (site x) D :=
  (inclusion S hS).sheafPushforwardContinuous D _ _

end ScottishEighteen.PairSite
end
