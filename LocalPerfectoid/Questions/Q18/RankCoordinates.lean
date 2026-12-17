module
public import LocalPerfectoid.Questions.Q18.RankKernel

/-! # Coordinates on any sheaf quotient by a power of p -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

open CategoryTheory.Limits
variable {L K : AbSheaf (S := S)} {p n d : ℕ} [Fact p.Prime] {f : L ⟶ K}

namespace ReducedCoordinates

variable (h : (p ^ ((n + 1) + 1) • 𝟙 L) = 0) (hq : IsReductionQuotient f p n)
    (e : Trivialization L U (Vectors p d (n + 1)))

omit [Fact p.Prime] in
theorem onto (a : V ⟶ U) : Function.Surjective (red e a) := by
  choose l hl using ZMod.ringHom_surjective (modMap p n)
  intro z
  refine ⟨(e.coordinates a).symm (LocallyConstant.map (fun v ↦ l ∘ v) z), ?_⟩
  refine LocallyConstant.ext fun x ↦ funext fun j ↦ ?_
  change modMap p n ((e.coordinates a) ((e.coordinates a).symm _) x j) = _
  rw [AddEquiv.apply_symm_apply]
  exact hl _

include h hq e in
/-- On each trivializing chart the locally surjective quotient morphism
is surjective on sections, by gluing normalized representatives. -/
theorem sections : Function.Surjective (f.hom.app (op U)) := by
  have hs := Quot.cokernel_surjective f hq.choose_spec.some
  choose l hl using ZMod.ringHom_surjective (modMap p n)
  let fix {V : Etale S} (a : V ⟶ U) (w : Sections L V) :=
    (e.coordinates a).symm (LocallyConstant.map (fun v ↦ l ∘ v) (red e a w))
  have he {V : Etale S} (a : V ⟶ U) (w : Sections L V) (x : (space V).obj) :
      e.coordinates a (fix a w) x = l ∘ red e a w x := by
    unfold fix
    rw [AddEquiv.apply_symm_apply]
    rfl
  have nat {V W : Etale S} (a : V ⟶ U) (b : W ⟶ V) (w : Sections L V) :
      L.obj.map b.op (fix a w) = fix (b ≫ a) (L.obj.map b.op w) := by
    apply (e.coordinates (b ≫ a)).injective
    refine LocallyConstant.ext fun y ↦ ?_
    rw [e.natural, he, he]
    change l ∘ (modMap p n ∘ e.coordinates a w (base b y)) =
      l ∘ (modMap p n ∘ e.coordinates (b ≫ a) (L.obj.map b.op w) y)
    rw [e.natural]
  have hrep {V : Etale S} (a : V ⟶ U) (w : Sections L V) :
      f.hom.app (op V) (fix a w) = f.hom.app (op V) w := by
    rw [equal_iff h hq e a]
    refine LocallyConstant.ext fun x ↦ funext fun j ↦ ?_
    change modMap p n (e.coordinates a (fix a w) x j) = _
    rw [he]
    exact hl _
  intro z
  let C := Presheaf.imageSieve f.hom z
  have hc : C ∈ etaleSite S U := Presheaf.imageSieve_mem _ f.hom _
  let w {V : Etale S} (a : V ⟶ U) (ha : C a) := Presheaf.localPreimage f.hom z a ha
  have hw {V : Etale S} (a : V ⟶ U) (ha : C a) :
      f.hom.app (op V) (w a ha) = K.obj.map a.op z :=
    Presheaf.app_localPreimage _ _ _ _
  let x : Presieve.FamilyOfElements (L.obj ⋙ forget _) C := fun _ a ha ↦ fix a (w a ha)
  have hx : x.Compatible := by
    intro V W Z b c a d ha hd hbd
    change L.obj.map b.op (fix a (w a ha)) = L.obj.map c.op (fix d (w d hd))
    rw [nat, nat, hbd]
    have hred : red e (c ≫ d) (L.obj.map b.op (w a ha)) =
        red e (c ≫ d) (L.obj.map c.op (w d hd)) := by
      rw [← equal_iff h hq, NatTrans.naturality_apply, NatTrans.naturality_apply, hw, hw,
        ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, ← op_comp, hbd]
    unfold fix
    rw [hred]
  obtain ⟨v, hv⟩ := ((forget_sheaf L) C hc x hx).exists
  refine ⟨v, ((forget_sheaf K) C hc).isSeparatedFor.ext ?_⟩
  intro V a ha
  change K.obj.map a.op (f.hom.app (op U) v) = K.obj.map a.op z
  have hfix : L.obj.map a.op v = fix a (w a ha) := hv _ _
  rw [← NatTrans.naturality_apply, hfix, hrep, hw]

theorem match_surjections {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (π : A →+ B) (ρ : A →+ C) (hp : Function.Surjective π) (hr : Function.Surjective ρ)
    (he : ∀ u v, π u = π v ↔ ρ u = ρ v) :
    ∃ e : B ≃+ C, ∀ u, e (π u) = ρ u := by
  choose l hl using hp
  let f : B →+ C := {
    toFun b := ρ (l b)
    map_zero' := by
      have he' : π (l 0) = π 0 := (hl _).trans (map_zero _).symm
      exact ((he _ _).mp he').trans (map_zero _)
    map_add' b c := by rw [← map_add, ← he, hl, map_add, hl, hl] }
  have h (u : A) : f (π u) = ρ u := (he _ _).mp (hl _)
  have hb : Function.Bijective f := by
    constructor
    · intro x y heq
      have he' := (he (l x) (l y)).mpr heq
      rwa [hl, hl] at he'
    · intro z
      obtain ⟨u, rfl⟩ := hr z
      exact ⟨π u, h u⟩
  exact ⟨AddEquiv.ofBijective f hb, h⟩

include h hq e in
theorem coordinates (a : V ⟶ U) :
    ∃ g : Sections K V ≃+ LocallyConstant (space V).obj (Vectors p d n),
      ∀ w, g (f.hom.app (op V) w) = red e a w :=
  match_surjections (f.hom.app (op V)).hom (red e a)
    (sections h hq (e.pull a)) (onto e a) (equal_iff h hq e a)

include h hq e in
theorem reduction : Reduction f p d n U := by
  choose g hg using fun (V : Etale S) (a : V ⟶ U) ↦ coordinates h hq e a
  refine ⟨e, ⟨fun {_} a ↦ g _ a, ?_⟩, fun V a w x ↦ congrArg (fun k ↦ k x) (hg V a w)⟩
  intro V W a b v x
  obtain ⟨w, rfl⟩ := sections h hq (e.pull a) v
  rw [← NatTrans.naturality_apply, hg, hg]
  change modMap p n ∘ e.coordinates (b ≫ a) (L.obj.map b.op w) x =
    modMap p n ∘ e.coordinates a w (base b x)
  rw [e.natural]

end ReducedCoordinates
end ScottishEighteen.Affinoid.Site
end
