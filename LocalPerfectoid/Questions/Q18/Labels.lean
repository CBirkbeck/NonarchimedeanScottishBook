module

public import LocalPerfectoid.Questions.Q18.LiftTest
public import LocalPerfectoid.Questions.Q18.SheetsPull

/-! # Trivializations of the underlying sheaf of sets -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V T Y : Etale S} {N : Type}
/-- A trivialization of the underlying sheaf of sets. -/
structure Labels (L : AbSheaf (S := S)) (T : Etale S) (N : Type) where
  coordinates {U : Etale S} (a : U ⟶ T) :
    L.obj.obj (op U) ≃ LocallyConstant (space U).obj N
  natural {U V : Etale S} (a : U ⟶ T) (b : V ⟶ U) (w : L.obj.obj (op U))
    (u : (space V).obj) :
    coordinates (b ≫ a) (L.obj.map b.op w) u = coordinates a w (base b u)

abbrev Sections (L : AbSheaf (S := S)) (U : Etale S) := ↥(L.obj.obj (op U))

theorem labels (z : L.obj.obj (op Y)) (h : ∀ Z, Works Z (L.obj ⋙ forget _) (Y := Y) z)
    {D : AdicSpace.{0}} {p : D ⟶ space T} {q : D ⟶ space Y}
    (H : Chart.Sheets p.hom N) (sq : IsPullback p q T.obj.hom Y.obj.hom) :
    Nonempty (Labels L T N) := by
  let vals (U : Etale S) (b : U ⟶ Y) := L.obj.map b.op z
  have hv (U : Etale S) : Function.Bijective (vals U) := by
    constructor
    · intro b c e
      exact (h U (vals U c)).unique e rfl
    · intro w
      exact (h U w).exists
  let v (U : Etale S) := Equiv.ofBijective _ (hv U)
  let f {U : Etale S} (a : U ⟶ T) (b : U ⟶ Y) :=
    sq.lift (adic a) (adic b) ((Over.w a.hom).trans (Over.w b.hom).symm)
  have h₁ {U : Etale S} (a : U ⟶ T) (b : U ⟶ Y) : f a b ≫ p = adic a :=
    sq.lift_fst _ _ _
  have h₂ {U : Etale S} (a : U ⟶ T) (b : U ⟶ Y) : f a b ≫ q = adic b :=
    sq.lift_snd _ _ _
  let d {U : Etale S} (a : U ⟶ T) (b : U ⟶ Y) : LocallyConstant (space U).obj N :=
    ⟨fun u ↦ H.label ((f a b).hom.base u),
      H.label.isLocallyConstant.comp_continuous (f a b).hom.base.hom.continuous⟩
  have hd {U : Etale S} (a : U ⟶ T) : Function.Bijective (d a) := by
    constructor
    · intro b c e
      have he : (f a b).hom = (f a c).hom :=
        (H.universal (space U).property.isSheafy (adic a).hom (d a c)).unique
          ⟨congrArg (fun j ↦ j.hom) (h₁ a b), DFunLike.congr_fun e⟩
          ⟨congrArg (fun j ↦ j.hom) (h₁ a c), fun _ ↦ rfl⟩
      exact ext ((h₂ a b).symm.trans ((congrArg (· ≫ q) (InducedCategory.hom_ext he)).trans
        (h₂ a c)))
    · intro w
      obtain ⟨j, ⟨hj, hj'⟩, -⟩ := H.universal (space U).property.isSheafy (adic a).hom w
      let k : space U ⟶ D := ObjectProperty.homMk j
      have hk : k ≫ p = adic a := InducedCategory.hom_ext hj
      let b : U ⟶ Y := over (k ≫ q) (by
        rw [Category.assoc, ← sq.w, ← Category.assoc, hk]
        exact Over.w a.hom)
      have he : f a b = k := sq.hom_ext ((h₁ _ _).trans hk.symm) (h₂ _ _)
      refine ⟨b, LocallyConstant.ext fun u ↦ ?_⟩
      change H.label ((f a b).hom.base u) = w u
      rw [he]
      exact hj' u
  refine ⟨⟨fun {U} a ↦ (v U).symm.trans (Equiv.ofBijective _ (hd a)), ?_⟩⟩
  intro U V a b w u
  let t := (v U).symm w
  have ht : L.obj.map t.op z = w := (v U).apply_symm_apply w
  have he : (v V).symm (L.obj.map b.op w) = b ≫ t := by
    apply (v V).injective
    rw [Equiv.apply_symm_apply]
    change _ = L.obj.map (b ≫ t).op z
    rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, ht]
  have hf : f (b ≫ a) (b ≫ t) = adic b ≫ f a t := sq.hom_ext
    (by rw [h₁, Category.assoc, h₁]; rfl) (by rw [h₂, Category.assoc, h₂]; rfl)
  change H.label ((f (b ≫ a) ((v V).symm (L.obj.map b.op w))).hom.base u) =
    H.label ((f a t).hom.base (base b u))
  rw [he, hf]
  exact congrArg H.label (PreAdicSpace.comp_base_apply _ _ _)

end ScottishEighteen.Affinoid.Site
end
