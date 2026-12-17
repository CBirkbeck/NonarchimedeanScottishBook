module

public import LocalPerfectoid.Questions.Q18.VectorTower

/-! # The inverse limit of the sheaves of vectors -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}

set_option maxHeartbeats 1200000

/-- Sections of the local system, with all reductions specified. -/
def VectorFamily (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) (U : Etale S) :=
  {a : ∀ n, Sections (L n) U // ∀ n, (f n).hom.app (op U) (a (n+1)) = a n}

namespace VectorFamily

variable {L : ℕ → AbSheaf (S := S)} {f : ∀ n, L (n+1) ⟶ L n}

def pull {U V : Etale S} (u : V ⟶ U) (a : VectorFamily L f U) : VectorFamily L f V := by
  refine ⟨fun n ↦ (L n).obj.map u.op (a.val n), ?_⟩
  intro n
  rw [← AddCommGrpCat.comp_apply, (f n).hom.naturality, AddCommGrpCat.comp_apply, a.property n]

variable (L f)

def presheaf : (Etale S)ᵒᵖ ⥤ Type where
  obj U := VectorFamily L f U.unop
  map a := TypeCat.ofHom (pull a.unop)
  map_id U := by
    ext w : 3
    refine Subtype.ext <| funext fun n ↦ ?_
    change (L n).obj.map (𝟙 U) (w.val n) = _
    rw [(L n).obj.map_id]; rfl
  map_comp a b := by
    ext w : 3
    refine Subtype.ext <| funext fun n ↦ ?_
    change (L n).obj.map (a ≫ b) (w.val n) = (L n).obj.map b ((L n).obj.map a (w.val n))
    rw [Functor.map_comp,AddCommGrpCat.comp_apply]

theorem isSheaf : Presieve.IsSheaf (etaleSite S) (presheaf L f) := by
  intro U D hd x hx
  let a (n : ℕ) : Presieve.FamilyOfElements ((L n).obj ⋙ forget _) D :=
    fun V u hu ↦ (show VectorFamily L f V from x u hu).val n
  have ha (n : ℕ) : (a n).Compatible := by
    intro V W Z b c u v hu hv h
    exact congrArg (fun w : VectorFamily L f Z ↦ w.val n) (hx b c hu hv h)
  choose w hw using fun n ↦ ((forget_sheaf (L n)) D hd (a n) (ha n)).exists
  let y (n : ℕ) : Sections (L n) U := w n
  have h (n : ℕ) {V} (u : V ⟶ U) (hu : D u) :
      (L n).obj.map u.op (y n) = (show VectorFamily L f V from x u hu).val n := hw n u hu
  have he (n : ℕ) : (f n).hom.app (op U) (y (n+1)) = y n := by
    apply ((forget_sheaf (L n)) D hd).isSeparatedFor.ext
    intro V u hu
    change (L n).obj.map u.op ((f n).hom.app _ _) = (L n).obj.map u.op _
    rw [← AddCommGrpCat.comp_apply, ← (f n).hom.naturality, AddCommGrpCat.comp_apply,
      h (n+1) u hu, h n u hu]
    exact (show VectorFamily L f V from x u hu).property n
  refine ⟨⟨y,he⟩,fun V u hu ↦ Subtype.ext (funext fun n ↦ hw n u hu),?_⟩
  intro z hz
  refine Subtype.ext <| funext fun n ↦ ((forget_sheaf (L n)) D hd).isSeparatedFor.ext ?_
  intro V u hu
  exact (congrArg (fun w : VectorFamily L f V ↦ w.val n) (hz u hu)).trans (hw n u hu).symm

end VectorFamily

variable (S) [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n)
    (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ Sections (L n) U)
    (hc : ∀ n U (a : U ⟶ obj (standard S (B (n+1)))),
        φ n U (a ≫ transition t S n (n+1) (Nat.le_succ _)) =
          (f n).hom.app (op U) (φ (n+1) U a))
    (hn : ∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
      φ n V (u ≫ a) = (L n).obj.map u.op (φ n U a))

def vectorFamilies (U : Etale S) : MorphismFamily S t U ≃ VectorFamily L f U where
  toFun a := ⟨fun n ↦ φ n U (a.val n),fun n ↦ by rw [← hc,a.property]⟩
  invFun a := ⟨fun n ↦ (φ n U).symm (a.val n), family_of_steps S t _ (by
    intro n
    apply (φ n U).injective
    rw [hc,Equiv.apply_symm_apply,Equiv.apply_symm_apply,a.property])⟩
  left_inv a := Subtype.ext <| funext fun n ↦ (φ n U).symm_apply_apply (a.val n)
  right_inv a := Subtype.ext <| funext fun n ↦ (φ n U).apply_symm_apply (a.val n)

def vectorFamiliesIso : MorphismFamily.presheaf S t ≅ VectorFamily.presheaf L f :=
  NatIso.ofComponents (fun U ↦ (vectorFamilies S t L f φ hc U.unop).toIso)
    (fun u ↦ by
      ext a : 3
      exact Subtype.ext <| funext fun n ↦ hn n _ _ u.unop (a.val n))

end ScottishEighteen.Affinoid
end
