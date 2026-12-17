module

public import LocalPerfectoid.Questions.Q18.Discrete
public import LocalPerfectoid.Questions.Q18.Trivial

/-! # Universal sections and representing models on the étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {T U V W Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

abbrev space (T : Etale S) := T.obj.left
abbrev adic {U V : Etale S} (f : U ⟶ V) := f.hom.left
abbrev base {U V : Etale S} (f : U ⟶ V) := f.hom.left.hom.base
abbrev Imm {U V : Etale S} (f : U ⟶ V) := PreAdicSpace.IsOpenImmersion f.hom.left.hom
abbrev over {U V : Etale S} (f : space U ⟶ space V) (h : f ≫ V.obj.hom = U.obj.hom) :
    U ⟶ V := ObjectProperty.homMk (Over.homMk f h)

abbrev object {X : AdicSpace.{0}} {f : X ⟶ overBase S}
    (h : IsEtaleLocalDescription f) : Etale S := ⟨Over.mk f, h⟩

theorem etale (T : Etale S) : IsEtaleLocalDescription T.obj.hom := T.property

theorem ext {f g : V ⟶ T} (h : adic f = adic g) : f = g :=
  InducedCategory.hom_ext (Over.OverMorphism.ext h)

theorem over_ext {f g : V ⟶ T} (h : (adic f).hom = (adic g).hom) : f = g :=
  ext (InducedCategory.hom_ext h)

theorem base_apply (a : U ⟶ V) (b : V ⟶ T) (x : (space U).obj) :
    base (a ≫ b) x = base b (base a x) := PreAdicSpace.comp_base_apply _ _ _

theorem mono (f : V ⟶ T) [Imm f] : Mono f where
  right_cancellation _ _ e := over_ext ((cancel_mono (adic f).hom).mp
    (congrArg (fun a ↦ (adic a).hom) e))

theorem factor {i : V ⟶ T} [Imm i] (g : U ⟶ T)
    (h : Set.range (base g) ⊆ Set.range (base i)) : ∃ b : U ⟶ V, b ≫ i = g := by
  obtain ⟨l, hl⟩ := (exists_comp_eq_iff_of_isOpenImmersion (adic i) (adic g)).mpr h
  have hl' : l ≫ V.obj.hom = U.obj.hom := by
    rw [← Over.w i.hom, ← Category.assoc, show i.hom.left = adic i from rfl, hl]
    exact Over.w g.hom
  exact ⟨over l hl', ext hl⟩

abbrev sub (T : Etale S) (O : Opens (space T).obj) : Etale S :=
  object ((etale T).isOpenImmersion_comp ((space T).ofRestrict O))

abbrev inc (T : Etale S) (O : Opens (space T).obj) : sub T O ⟶ T :=
  over ((space T).ofRestrict O) rfl

theorem range_inc (T : Etale S) (O : Opens (space T).obj) :
    Set.range (base (inc T O)) = (O : Set (space T).obj) := range_ofRestrict _ _

/-- Representation of sections of a sheaf in the slice, evaluated on
every small étale test object. -/
def Universal (f : V ⟶ T) (P : (Etale S)ᵒᵖ ⥤ Type) (x : P.obj (op V)) : Prop :=
  ∀ ⦃U : Etale S⦄ (a : U ⟶ T) (z : P.obj (op U)), ∃! b : U ⟶ V,
    b ≫ f = a ∧ P.map b.op x = z

theorem Universal.unique {f : V ⟶ T} {x : P.obj (op V)} (h : Universal f P x)
    {a b : U ⟶ V} (e : a ≫ f = b ≫ f) (he : P.map a.op x = P.map b.op x) : a = b :=
  (h _ _).unique ⟨e, he⟩ ⟨rfl, rfl⟩

/-- Restriction to an open subset of the base and its entire preimage. -/
theorem Universal.restrict {f : V ⟶ T} {x : P.obj (op V)} (h : Universal f P x)
    {a : U ⟶ T} {b : W ⟶ V} [Imm a] [Imm b] {g : W ⟶ U}
    (he : b ≫ f = g ≫ a) (hi : Set.range (base b) = base f ⁻¹' Set.range (base a)) :
    Universal g P (P.map b.op x) := by
  intro Z t z
  obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := h (t ≫ a) z
  have hr : Set.range (base d) ⊆ Set.range (base b) := by
    rw [hi]
    rintro _ ⟨y, rfl⟩
    rw [Set.mem_preimage, ← base_apply, hd, base_apply]
    exact Set.mem_range_self _
  obtain ⟨k, hk⟩ := factor d hr
  have := mono a
  have := mono b
  refine ⟨k, ⟨(cancel_mono a).mp ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← he, ← Category.assoc, hk, hd]
  · rw [← hk, op_comp, P.map_comp, types_comp_apply] at hd'
    exact hd'
  · rintro j ⟨h₁, h₂⟩
    apply (cancel_mono b).mp
    rw [hk]
    exact hu _ ⟨by rw [Category.assoc, he, ← Category.assoc, h₁],
      by rw [op_comp, P.map_comp, types_comp_apply]; exact h₂⟩

variable {A : Chart} [IsStablyUniform A.R] {f : A.XSpace ⟶ overBase S}
    (hf : IsEtaleLocalDescription f)

structure Model (P : (Etale S)ᵒᵖ ⥤ Type) {A : Chart} {f : A.XSpace ⟶ overBase S}
    (hf : IsEtaleLocalDescription f) where
  Y : Chart
  s : Chart.Hom A Y
  fin : s.IsFiniteEtale
  et : IsEtaleLocalDescription (Chart.morphism s ≫ f)
  x : P.obj (op (object et))
  universal : Universal (over (Chart.morphism s) (show _ ≫ (object hf).obj.hom =
    (object et).obj.hom from rfl)) P x

variable {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M] [Finite M]

theorem trivial (e : Trivialization L (object hf) M) :
    Nonempty (Model (L.obj ⋙ forget _) hf) := by
  obtain ⟨Y, s, v, hs, ⟨H⟩, hv⟩ := Chart.discrete A M
  have het : IsEtaleLocalDescription (Chart.morphism s ≫ f) := by
    let i (m : M) : A.XSpace ⟶ Y.XSpace := ObjectProperty.homMk (H.i m)
    have : ∀ m, PreAdicSpace.IsOpenImmersion (i m).hom := H.imm
    apply IsEtaleLocalDescription.of_jointly_surjective hf.isAnalytic_target i
    · intro y
      obtain ⟨m, z, hz⟩ := (H.fibre y).exists
      exact ⟨m, z, hz⟩
    · intro m
      rw [← Category.assoc, show i m ≫ Chart.morphism s = 𝟙 _ from
        InducedCategory.hom_ext (H.ret m), Category.id_comp]
      exact hf
  let a : object het ⟶ object hf := over (Chart.morphism s) rfl
  let x := (e.coordinates a).symm v
  refine ⟨⟨Y, s, hs, het, x, ?_⟩⟩
  intro Z t z
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := hv (space Z) (adic t) (e.coordinates t z)
  have h : k ≫ (object het).obj.hom = Z.obj.hom := by
    change k ≫ Chart.morphism s ≫ f = _
    rw [← Category.assoc, hk]
    exact Over.w t.hom
  let b : Z ⟶ object het := over k h
  have hb : b ≫ a = t := ext hk
  refine ⟨b, ⟨hb, ?_⟩, ?_⟩
  · change L.obj.map b.op x = z
    apply (e.coordinates t).injective
    apply LocallyConstant.ext
    intro y
    have he := e.natural a b x y
    rw [hb, show e.coordinates a x = v from (e.coordinates a).apply_symm_apply _] at he
    exact he.trans (hk' y)
  · rintro j ⟨hj, hj'⟩
    change j ≫ a = t at hj
    change L.obj.map j.op x = z at hj'
    refine ext (hu (adic j) ⟨congrArg adic hj, ?_⟩)
    intro y
    have he := e.natural a j x y
    rwa [hj, hj', show e.coordinates a x = v from (e.coordinates a).apply_symm_apply _,
      eq_comm] at he

end ScottishEighteen.Affinoid.Site
end
