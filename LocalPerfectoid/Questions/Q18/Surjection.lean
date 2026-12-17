module

public import LocalPerfectoid.Questions.Q18.Trivial

/-! # Surjectivity on sections over connected objects -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory AlgebraicGeometry
open TopologicalSpace Opposite FibreSite

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] {S : Pair A}
    {L K : AbSheaf (S := S)} {T : Etale S} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Each section on a nonempty object lifts on some nonempty étale object
over it. In particular this holds for locally surjective maps with lifting
families jointly surjective on adic points. -/
def HasLocalLifts (f : L ⟶ K) : Prop :=
  ∀ (U : Etale S), Nonempty U.obj.left.obj → ∀ z : K.obj.obj (op U),
    ∃ (V : Etale S) (a : V ⟶ U) (w : L.obj.obj (op V)),
      Nonempty V.obj.left.obj ∧ f.hom.app (op V) w = K.obj.map a.op z

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]

theorem Trivialization.constant_somewhere (e : Trivialization L T M)
    {U : Etale S} (a : U ⟶ T) (u : U.obj.left.obj) (z : L.obj.obj (op U)) :
    ∃ (V : Etale S) (b : V ⟶ U) (m : M), Nonempty V.obj.left.obj ∧
      L.obj.map b.op z = e.sectionMap (b ≫ a) m := by
  let t := e.coordinates a z
  let W : Opens U.obj.left.obj := ⟨{v | t v = t u}, (t.isLocallyConstant.isClopen_fiber _).2⟩
  let i := U.obj.left.ofRestrict W
  have h : AdicSpace.IsEtaleLocalDescription U.obj.hom := U.property
  let V : Etale S := ⟨Over.mk (i ≫ U.obj.hom), h.isOpenImmersion_comp i⟩
  let b : V ⟶ U := ObjectProperty.homMk (Over.homMk i rfl)
  refine ⟨V, b, t u, ⟨⟨u, rfl⟩⟩, (e.coordinates (b ≫ a)).injective ?_⟩
  apply LocallyConstant.ext
  intro v
  rw [e.section_eq, e.natural]
  change t ((U.obj.left.ofRestrict W).hom.base v) = t u
  exact (congrArg t (ofRestrict_base_apply _ _ v)).trans v.property

theorem section_onto [ConnectedSpace T.obj.left.obj] (f : L ⟶ K) (hf : HasLocalLifts f)
    (e : Trivialization L T M) (d : Trivialization K T N) :
    Function.Surjective (f.hom.app (op T)) := by
  intro z
  obtain ⟨U, a, w, ⟨u⟩, hw⟩ := hf T inferInstance z
  obtain ⟨V, b, m, hv, hb⟩ := e.constant_somewhere a u w
  let l := e.sectionMap (𝟙 T) m
  let c := b ≫ a
  have h : L.obj.map c.op l = L.obj.map b.op w := by
    unfold l
    rw [e.section_natural, Category.comp_id, hb]
  have hh : K.obj.map c.op (f.hom.app (op T) l) = K.obj.map c.op z := by
    rw [← AddCommGrpCat.comp_apply, ← f.hom.naturality, AddCommGrpCat.comp_apply, h,
      ← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, hw]
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
    rfl
  refine ⟨l, ?_⟩
  obtain ⟨r, hr⟩ := d.section_surj (𝟙 T) (f.hom.app (op T) l)
  obtain ⟨s, hs⟩ := d.section_surj (𝟙 T) z
  rw [← hr, ← hs, d.section_natural, d.section_natural] at hh
  rw [← hr, ← hs, d.section_inj _ hh]

end ScottishEighteen.Affinoid
end
