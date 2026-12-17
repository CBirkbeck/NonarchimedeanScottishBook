module

public import LocalPerfectoid.Questions.Q18.PullFull
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-! # Descent of maps into finite étale charts along faithfully flat covers -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open scoped TensorProduct
variable
    {A B C D E : Chart}

theorem ff_injective {i : Hom B C} (hi : i.toRingHom.FaithfullyFlat) :
    Function.Injective i.toRingHom := by
  let _ := i.toRingHom.toAlgebra
  have : Module.FaithfullyFlat B.R C.R := hi
  exact FaithfulSMul.algebraMap_injective B.R C.R

theorem descend_ring {i : Hom B C} (hi : i.toRingHom.FaithfullyFlat)
    {p q : Hom C D} (h : Chart.RingLift i i p q)
    (b : E.R →+* C.R) (hb : p.toRingHom.comp b = q.toRingHom.comp b) :
    ∃ l : E.R →+* B.R, i.toRingHom.comp l = b := by
  let _ := i.toRingHom.toAlgebra
  have : Module.FaithfullyFlat B.R C.R := hi
  let a : C.R →+* C.R ⊗[B.R] C.R := Algebra.TensorProduct.includeLeftRingHom
  let c : C.R →+* C.R ⊗[B.R] C.R := Algebra.TensorProduct.includeRight.toRingHom
  have hac : a.comp i.toRingHom = c.comp i.toRingHom := by
    apply RingHom.ext
    intro x
    exact sub_eq_zero.mp (Algebra.TensorProduct.includeLeftSubRight_algebraMap_zero
      (S := C.R) x)
  obtain ⟨v, hv, hv'⟩ := h _ a c hac
  have eq : a.comp b = c.comp b := by rw [← hv, ← hv', RingHom.comp_assoc, RingHom.comp_assoc, hb]
  have hr (x : E.R) : ∃ y, i.toRingHom y = b x := by
    change b x ∈ Set.range (algebraMap B.R C.R)
    rw [← (Algebra.IsEffective.of_faithfullyFlat B.R C.R).eqLocus_includeLeft_includeRight]
    exact DFunLike.congr_fun eq x
  choose l hl using hr
  have inj := ff_injective hi
  exact ⟨{ toFun := l
           map_zero' := inj (by rw [hl, map_zero, map_zero])
           map_one' := inj (by rw [hl, map_one, map_one])
           map_mul' := fun x y ↦ inj (by rw [hl, map_mul, map_mul, hl, hl])
           map_add' := fun x y ↦ inj (by rw [hl, map_add, map_add, hl, hl]) }, RingHom.ext hl⟩

theorem ff_cancel {i : Hom B C} (hi : i.toRingHom.FaithfullyFlat)
    {a b : B.XSpace ⟶ E.XSpace} (he : morphism i ≫ a = morphism i ≫ b) : a = b := by
  obtain ⟨x, hx⟩ := Chart.full (A := E) (B := B) a.hom
  obtain ⟨y, hy⟩ := Chart.full (A := E) (B := B) b.hom
  have e : i.comp x = i.comp y := Chart.faithful (by
    rw [map_comp, map_comp, hx, hy]
    exact congrArg (fun t ↦ t.hom) he)
  have er := congrArg Pair.Hom.toRingHom e
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp] at er
  have e' : x = y := Pair.Hom.ext (RingHom.ext fun z ↦ ff_injective hi
    (DFunLike.congr_fun er z))
  exact InducedCategory.hom_ext (hx.symm.trans (e' ▸ hy))

/-- Descend a map to a finite étale target from an affinoid cover.
Its continuity and the condition on integral elements follow from the
finite étale target's own topology and plus ring. -/
theorem descend_map {i : Hom B C} (hi : i.toRingHom.FaithfullyFlat)
    {p q : Hom C D} (h : Chart.RingLift i i p q)
    {t : Hom A E} (ht : t.IsFiniteEtale) (f : Hom A B) (g : C.XSpace ⟶ E.XSpace)
    (hg : g ≫ morphism t = morphism i ≫ morphism f) (e : morphism p ≫ g = morphism q ≫ g) :
    ∃ l : B.XSpace ⟶ E.XSpace, morphism i ≫ l = g ∧ l ≫ morphism t = morphism f := by
  obtain ⟨b, hb⟩ := Chart.full (A := E) (B := C) g.hom
  have h₁ : p.comp b = q.comp b := Chart.faithful (by
    rw [map_comp, map_comp, hb]
    exact congrArg (fun t ↦ t.hom) e)
  have h₂ : b.comp t = i.comp f := Chart.faithful (by
    rw [map_comp, map_comp, hb]
    exact congrArg (fun t ↦ t.hom) hg)
  have e₁ := congrArg Pair.Hom.toRingHom h₁
  have e₂ := congrArg Pair.Hom.toRingHom h₂
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp] at e₁ e₂
  obtain ⟨l, hl⟩ := descend_ring (E := E) hi h b.toRingHom e₁
  have h₃ : l.comp t.toRingHom = f.toRingHom := by
    apply RingHom.ext
    intro x
    apply ff_injective hi
    exact (DFunLike.congr_fun hl (t.toRingHom x)).trans (DFunLike.congr_fun e₂ x)
  obtain ⟨r, hr⟩ := ht.exists_hom f l h₃
  have h₄ : i.comp r = b := Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp, hr, hl])
  have h₅ : r.comp t = f := Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp, hr, h₃])
  exact ⟨morphism r, InducedCategory.hom_ext ((map_comp i r).symm.trans (h₄ ▸ hb)),
    InducedCategory.hom_ext ((map_comp r t).symm.trans (congrArg (fun j ↦ map j) h₅))⟩

end ScottishEighteen.Affinoid.Site
end
