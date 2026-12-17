module
public import LocalPerfectoid.Questions.Q18.FrameFamilies

/-! # The sheaf of compatible frames -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

/-- All compatible frames as a presheaf of sets. -/
def FrameFamily.presheaf (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) (p : ℕ) :
    (Etale S)ᵒᵖ ⥤ Type where
  obj U := FrameFamily L f p U.unop
  map a := TypeCat.ofHom (FrameFamily.pull a.unop)
  map_id U := by
    ext w : 3
    refine Subtype.ext <| funext fun n ↦ Subtype.ext <| funext fun j ↦ ?_
    change (L n).obj.map (𝟙 U) ((w.val n).val j) = _
    rw [(L n).obj.map_id]; rfl
  map_comp a b := by
    ext w : 3
    refine Subtype.ext <| funext fun n ↦ Subtype.ext <| funext fun j ↦ ?_
    change (L n).obj.map (a ≫ b) ((w.val n).val j) =
      (L n).obj.map b ((L n).obj.map a ((w.val n).val j))
    rw [Functor.map_comp,AddCommGrpCat.comp_apply]

/-- Glue at each finite level. The equations descend by separatedness
of the coefficient sheaves. -/
theorem FrameFamily.isSheaf (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) (p : ℕ) :
    Presieve.IsSheaf (etaleSite S) (FrameFamily.presheaf L f p) := by
  intro U D hd x hx
  let a (n : ℕ) : Presieve.FamilyOfElements (rankFrames (L n) p n) D :=
    fun V u hu ↦ (show FrameFamily L f p V from x u hu).val n
  have ha (n : ℕ) : (a n).Compatible := by
    intro V W Z b c u v hu hv h
    exact congrArg (fun w : FrameFamily L f p Z ↦ w.val n) (hx b c hu hv h)
  choose w hw using fun n ↦ ((rank_sheaf (L n) p n) D hd (a n) (ha n)).exists
  let y (n : ℕ) : RankFrame (L n) p n U := w n
  have h (n j : ℕ) {V} (u : V ⟶ U) (hu : D u) :
      (L n).obj.map u.op ((y n).val j) =
        ((show FrameFamily L f p V from x u hu).val n).val j :=
    congrArg (fun w : RankFrame (L n) p n V ↦ w.val j) (hw n u hu)
  have he (n j : ℕ) : (f n).hom.app (op U) ((y (n+1)).val j) = (y n).val j := by
    apply ((forget_sheaf (L n)) D hd).isSeparatedFor.ext
    intro V u hu
    change (L n).obj.map u.op ((f n).hom.app _ _) = (L n).obj.map u.op _
    rw [← AddCommGrpCat.comp_apply, ← (f n).hom.naturality, AddCommGrpCat.comp_apply,
      h (n+1) j u hu, h n j u hu]
    exact (show FrameFamily L f p V from x u hu).property n j
  refine ⟨⟨y,he⟩,fun V u hu ↦ Subtype.ext (funext fun n ↦ hw n u hu),?_⟩
  intro z hz
  refine Subtype.ext <| funext fun n ↦ (rank_sheaf (L n) p n D hd).isSeparatedFor.ext ?_
  intro V u hu
  exact (congrArg (fun w : FrameFamily L f p V ↦ w.val n) (hz u hu)).trans (hw n u hu).symm

def FrameFamily.sheaf (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) (p : ℕ) :
    Sheaf (etaleSite S) (Type) :=
  ⟨presheaf L f p, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf L f p)⟩

variable (S) [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

def MorphismFamily.presheaf : (Etale S)ᵒᵖ ⥤ Type where
  obj U := MorphismFamily S t U.unop
  map a := TypeCat.ofHom (MorphismFamily.pull a.unop)
  map_id U := by
    ext w : 3
    exact Subtype.ext <| funext fun n ↦ Category.id_comp (w.val n)
  map_comp a b := by
    ext w : 3
    exact Subtype.ext <| funext fun n ↦ Category.assoc _ _ (w.val n)

variable (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) {p : ℕ}
    (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ RankFrame (L n) p n U)
    (hc : ∀ n U (a : U ⟶ obj (standard S (B (n+1)))) j,
      (φ n U (a ≫ transition t S n (n+1) (Nat.le_succ _))).val j =
        (f n).hom.app (op U) ((φ (n+1) U a).val j))
    (hn : ∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
      φ n V (u ≫ a) = rankPull u (φ n U a))

/-- The natural equivalence assembled as an isomorphism of presheaves. -/
def frameFamiliesIso :
    MorphismFamily.presheaf S t ≅ FrameFamily.presheaf L f p :=
  NatIso.ofComponents (fun U ↦ (frameFamilies S t L f φ hc U.unop).toIso)
    (fun u ↦ by
      ext a : 3
      exact frameFamilies_natural S t L f φ hc hn u.unop a)

include hn hc in
theorem MorphismFamily.isSheaf :
    Presieve.IsSheaf (etaleSite S) (MorphismFamily.presheaf S t) :=
  Presieve.isSheaf_iso _ (frameFamiliesIso S t L f φ hc hn).symm (FrameFamily.isSheaf L f p)

def MorphismFamily.sheaf : Sheaf (etaleSite S) (Type) :=
  ⟨presheaf S t, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf S t L f φ hc hn)⟩

/-- The tower of finite levels represents the compatible frames as a sheaf. -/
def frameFamiliesSheafIso :
    MorphismFamily.sheaf S t L f φ hc hn ≅ FrameFamily.sheaf L f p :=
  ObjectProperty.isoMk _ (frameFamiliesIso S t L f φ hc hn)

end ScottishEighteen.Affinoid
end
