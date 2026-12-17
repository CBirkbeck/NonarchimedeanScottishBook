module
public import LocalPerfectoid.Questions.Q18.BigQuotient

/-! # Normalized representatives on tests with constant fibre map -/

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

namespace Quot
variable {L K : AbSheaf (S := S)} {f : L ⟶ K} {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem selector (r : M →+ N) :
    ∃ t : N → N, (∀ x y : N, (∃ v : M, r v = x - y) → t x = t y) ∧
      ∃ s : N → M, ∀ x, r (s x) = x - t x := by
  let π := QuotientAddGroup.mk' r.range
  choose l hl using QuotientAddGroup.mk'_surjective r.range
  have he (x : N) : π (l (π x)) = π x := hl _
  have h (x : N) : ∃ v : M, r v = x - l (π x) := by
    apply AddMonoidHom.mem_range.mp
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π (x - l (π x)) = 0
    rw [map_sub, he, sub_self]
  choose s hs using h
  refine ⟨fun x ↦ l (π x), ?_, s, hs⟩
  intro x y hxy
  have eq : π x = π y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hxy
  exact congrArg l eq

structure Normalizer (f : L ⟶ K) (U : Etale S) where
  fix {V : Etale S} (a : V ⟶ U) : Sections K V → Sections K V
  natural {V W : Etale S} (a : V ⟶ U) (b : W ⟶ V) (z : Sections K V) :
    K.obj.map b.op (fix a z) = fix (b ≫ a) (K.obj.map b.op z)
  represents {V : Etale S} (a : V ⟶ U) (z : Sections K V) :
    q f V (fix a z) = q f V z
  equal {V : Etale S} (a : V ⟶ U) (x y : Sections K V)
    (w : Sections L V) (h : f.hom.app (op V) w = x - y) : fix a x = fix a y

theorem normalize (e : Trivialization L U M) (g : Trivialization K U N)
    (r : M →+ N) (hr : ∀ x : (space U).obj, fibreMap f e g x = r) :
    Nonempty (Normalizer f U) := by
  obtain ⟨t, ht, s, hs⟩ := selector r
  let fix {V : Etale S} (a : V ⟶ U) (z : Sections K V) :=
    (g.coordinates a).symm (LocallyConstant.map t (g.coordinates a z))
  have eval {V : Etale S} (a : V ⟶ U) (z : Sections K V) (x : (space V).obj) :
      g.coordinates a (fix a z) x = t (g.coordinates a z x) := by
    unfold fix
    rw [AddEquiv.apply_symm_apply]
    rfl
  have h {V : Etale S} (a : V ⟶ U) (z : Sections L V) (x : (space V).obj) :
      g.coordinates a (f.hom.app (op V) z) x = r (e.coordinates a z x) := by
    rw [← fibreMap_applyOn f e g, hr]
  refine ⟨⟨fix, ?_, ?_, ?_⟩⟩
  · intro V W a b z
    apply (g.coordinates (b ≫ a)).injective
    exact LocallyConstant.ext fun x ↦ by rw [eval, g.natural, g.natural, eval]
  · intro V a z
    let u := (e.coordinates a).symm (LocallyConstant.map s (g.coordinates a z))
    have hu : f.hom.app (op V) u = z - fix a z := by
      apply (g.coordinates a).injective
      refine LocallyConstant.ext fun x ↦ ?_
      rw [h, map_sub, sub_apply, eval]
      unfold u
      rw [AddEquiv.apply_symm_apply]
      exact hs _
    apply Eq.symm
    rw [← sub_eq_zero, ← map_sub, ← hu, kill]
  · intro V a x y w hw
    apply (g.coordinates a).injective
    refine LocallyConstant.ext fun z ↦ ?_
    rw [eval, eval]
    exact ht _ _ ⟨e.coordinates a w z, by rw [← h, hw, map_sub, sub_apply]⟩

theorem Normalizer.equal_of_q (D : Normalizer f U) (a : V ⟶ U) (x y : Sections K V)
    (h : q f V x = q f V y) : D.fix a x = D.fix a y := by
  have hc := kernel f (x - y) (by rw [map_sub, h, sub_self])
  apply ((forget_sheaf K) _ hc).isSeparatedFor.ext
  rintro W b ⟨w, hw⟩
  change K.obj.map b.op (D.fix a x) = K.obj.map b.op (D.fix a y)
  rw [D.natural, D.natural]
  exact D.equal _ _ _ w (hw.trans (map_sub _ _ _))

theorem sheaf (f : L ⟶ K) :
    Presieve.IsSheaf (etaleSite S) ((big f).obj ⋙ forget _) :=
  Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft (big f).obj (forget _).coreprW)
    ((big f).property (forget _).coreprX)

theorem Normalizer.surjective (D : Normalizer f U) : Function.Surjective (q f U) := by
  intro z
  let C := repSieve f z
  have hc : C ∈ etaleSite S U := rep_cover f z
  let w {V : Etale S} (a : V ⟶ U) (ha : C a) : Sections K V :=
    (show ∃ t, q f V t = (big f).obj.map a.op z from ha).choose
  have hw {V : Etale S} (a : V ⟶ U) (ha : C a) :
      q f V (w a ha) = (big f).obj.map a.op z := Exists.choose_spec ha
  let x : Presieve.FamilyOfElements (K.obj ⋙ forget _) C := fun _ a ha ↦ D.fix a (w a ha)
  have hx : x.Compatible := by
    intro V W Z b c a d ha hd he
    change K.obj.map b.op (D.fix a (w a ha)) = K.obj.map c.op (D.fix d (w d hd))
    rw [D.natural, D.natural, he]
    apply D.equal_of_q
    rw [Quot.natural, Quot.natural, hw a ha, hw d hd, ← AddCommGrpCat.comp_apply,
      ← AddCommGrpCat.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, he]
  obtain ⟨u, hu⟩ := ((forget_sheaf K) C hc x hx).exists
  refine ⟨u, ((sheaf f) C hc).isSeparatedFor.ext ?_⟩
  intro V a ha
  change (big f).obj.map a.op (q f U u) = (big f).obj.map a.op z
  have hh : K.obj.map a.op u = D.fix a (w a ha) := hu a ha
  rw [← Quot.natural, hh, D.represents, hw a ha]

end Quot
end ScottishEighteen.Affinoid.Site
end
