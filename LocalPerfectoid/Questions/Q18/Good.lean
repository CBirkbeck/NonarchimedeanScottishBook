module

public import LocalPerfectoid.Questions.Q18.LocalModel

/-! # Affinoid étale test charts over an open base -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M] [Finite M]
    {A B C D : Chart} {P : (Etale S)ᵒᵖ ⥤ Type}

theorem morphism_comp (t : Hom B C) (s : Hom A B) :
    morphism (t.comp s) = morphism t ≫ morphism s := InducedCategory.hom_ext (map_comp t s)

theorem pull_open {U V X Y : AdicSpace.{0}} {p : U ⟶ V} {q : U ⟶ X} {i : V ⟶ Y}
    {g : X ⟶ Y} [hi : PreAdicSpace.IsOpenImmersion i.hom] (h : IsPullback p q i g) :
    PreAdicSpace.IsOpenImmersion q.hom := by
  let O : Opens X.obj := ⟨g.hom.base ⁻¹' Set.range i.hom.base,
    hi.base_open.isOpen_range.preimage g.hom.base.hom.continuous⟩
  let j := X.ofRestrict O
  have hj : PreAdicSpace.IsOpenImmersion j.hom := by
    unfold j
    rw [ofRestrict_hom]
    infer_instance
  have hr : Set.range j.hom.base = g.hom.base ⁻¹' Set.range i.hom.base := range_ofRestrict _ _
  obtain ⟨t, ht⟩ := (exists_comp_eq_iff_of_isOpenImmersion i (j ≫ g)).mpr (by
    rintro _ ⟨x, rfl⟩
    change (j.hom ≫ g.hom).base x ∈ _
    rw [PreAdicSpace.comp_base_apply]
    exact hr.le (Set.mem_range_self x))
  have h' := isPullback_of_isOpenImmersion t j i g ht hr.ge
  let e := h.isoIsPullback _ _ h'
  have he : ((ObjectProperty.ι PreAdicSpace.isAdic).mapIso e).hom ≫ j.hom = q.hom :=
    congrArg InducedCategory.Hom.hom (h.isoIsPullback_hom_snd _ _ h')
  rw [← he]
  infer_instance

/-- Affinoid étale test chart contained in an open base, with a chosen
factorization into an open, a finite étale map and an open. -/
def Good (l : Hom (std S) A) (a : D.XSpace ⟶ A.XSpace) : Prop :=
  ∃ (V F : Chart) (v : Hom (std S) V) (s : Hom V F) (q : Hom A F) (i : D.XSpace ⟶ F.XSpace),
    IsStablyUniform F.R ∧ PreAdicSpace.IsOpenImmersion (map v) ∧ s.IsFiniteEtale ∧
    PreAdicSpace.IsOpenImmersion i.hom ∧ morphism q ≫ morphism l = morphism s ≫ morphism v ∧
    a = i ≫ morphism q

variable {l : Hom (std S) A} {a : D.XSpace ⟶ A.XSpace}

theorem Good.et (h : Good l a) : IsEtaleLocalDescription (a ≫ morphism l) := by
  obtain ⟨V, F, v, s, q, i, _, hv, hs, hi, he, rfl⟩ := h
  rw [Category.assoc, he]
  have : PreAdicSpace.IsOpenImmersion (morphism v).hom := hv
  exact ((IsEtaleLocalDescription.of_isFiniteEtale
    (isFiniteEtale_comapOfPair _ _ _ hs)).comp_isOpenImmersion
    (morphism v) (IsAnalytic.ofPair _ _)).isOpenImmersion_comp i

theorem Good.pull {s : Hom A B} (h : Good l a) (hs : s.IsFiniteEtale)
    {p : C.XSpace ⟶ D.XSpace} {j : C.XSpace ⟶ B.XSpace}
    (sq : IsPullback p j a (morphism s)) : Good l (p ≫ a) := by
  obtain ⟨V, F, v, t, q, i, _, hv, ht, hi, he, rfl⟩ := h
  obtain ⟨W, u, k, hu, hp⟩ := Chart.pull q s hs
  let f := hp.lift (p ≫ i) j (by rw [Category.assoc, sq.w])
  have hf : PreAdicSpace.IsOpenImmersion f.hom := pull_open (sq.of_bot' hp)
  have ef : f ≫ morphism u = p ≫ i := hp.lift_fst _ _ _
  exact ⟨V, W, v, u.comp t, u.comp q, f, stable hu, hv, hu.comp ht, hf,
    by rw [morphism_comp, morphism_comp, Category.assoc, he, Category.assoc],
    by rw [morphism_comp, ← Category.assoc f, ef, Category.assoc]⟩

end ScottishEighteen.Affinoid.Site
end
