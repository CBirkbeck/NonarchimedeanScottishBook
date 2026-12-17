module
public import LocalPerfectoid.Questions.Q25.AffineSquare
public import LocalPerfectoid.Questions.Q09.LaurentTree
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-! # A cut along a ratio on an arbitrary affinoid presentation of a rational open -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq

open ScottishNine.LaurentTree
namespace AffineOpen
variable {X : PreAdicSpace.{0}} (a : AffineOpen X)

theorem chart_ratio (d : AffineOpen X) (p : a.Q.Presentation)
    (hd : Set.range d.j.base = a.j.base '' domain a.S.plus p)
    (c : a.Bˣ) (u b : a.B) (h : Lower a.S.plus p c b) :
    ∃ z : d.B,
      d.j.base '' {x : spa d.S.plus | x.val.valuation z ≤ 1} =
        a.j.base '' domain a.S.plus (branch p c u b) ∧
      d.j.base '' {x : spa d.S.plus | 1 ≤ x.val.valuation z} =
        a.j.base '' domain a.S.plus (branch p c b u) ∧
      d.j.base '' {x : spa d.S.plus | x.val.valuation z = 1} =
        a.j.base '' domain a.S.plus (overlap p c u b) := by
  have hle : Set.range d.j.base ⊆ Set.range a.j.base := by
    rw [hd]; exact Set.image_subset_range _ _
  let l := IsOpenImmersion.lift a.j d.j hle
  have hl : l ≫ a.j = d.j := IsOpenImmersion.lift_fac _ _ _
  let t := a.pull d l
  have he (y : spa d.S.plus) : a.j.base (t.spaComap y) = d.j.base y := by
    have ev := presentationLimitPreAdicSpacePairComap_base_apply a.Q d.Q a.hQ d.hQ
      (d.hS.isSheaf d.Q d.hQ) t y
    unfold t pull at ev
    rw [presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom] at ev
    exact (congrArg a.j.base ev.symm).trans (congrArg (fun g ↦ g.base y) hl)
  have ht (y : spa d.S.plus) : t.spaComap y ∈ domain a.S.plus p := by
    have hx : d.j.base y ∈ a.j.base '' domain a.S.plus p := hd ▸ Set.mem_range_self y
    obtain ⟨x, hx, hxe⟩ := hx
    exact a.j.isOpenEmbedding.injective (hxe.trans (he y).symm) ▸ hx
  have hb : IsUnit (t.toRingHom b) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp d.S.plus d.S.isRingOfIntegralElements _).mpr
    intro v hv
    let x := t.spaComap ⟨v, hv⟩
    have hx : 0 < x.val.valuation b :=
      (pos_iff_ne_zero.mpr (c.isUnit.map x.val.valuation).ne_zero).trans_le (h x (ht _))
    have hn : b ∉ x.val.supp := (mem_supp_iff_valuation_eq_zero ..).not.mpr hx.ne'
    unfold x at hn
    rw [Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at hn
    exact hn
  let z := (↑hb.unit⁻¹ : d.B) * t.toRingHom u
  have hz : t.toRingHom b * z = t.toRingHom u := by
    unfold z
    rw [← mul_assoc, hb.mul_val_inv, one_mul]
  have him (C : spa d.S.plus → Prop) (D : spa a.S.plus → Prop)
      (hh : ∀ y, C y ↔ D (t.spaComap y)) :
      d.j.base '' {y | C y} = a.j.base '' {x ∈ domain a.S.plus p | D x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨t.spaComap y, ⟨ht y, (hh y).mp hy⟩, he y⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      obtain ⟨w, hw⟩ : a.j.base y ∈ Set.range d.j.base := by
        rw [hd]; exact Set.mem_image_of_mem _ hy
      have e := a.j.isOpenEmbedding.injective ((he w).trans hw)
      exact ⟨w, (hh w).mpr (by rwa [e]), hw⟩
  have hp (y : spa d.S.plus) : 0 < y.val.valuation (t.toRingHom b) :=
    pos_iff_ne_zero.mpr (hb.map y.val.valuation).ne_zero
  have h₁ (y : spa d.S.plus) : y.val.valuation z ≤ 1 ↔
      (t.spaComap y).val.valuation u ≤ (t.spaComap y).val.valuation b := by
    rw [Pair.Hom.spaComap_val, valuation_le_iff, comap_vle, ← valuation_le_iff, ← hz,
      map_mul _ (t.toRingHom b) z,
      ← mul_le_mul_iff_right₀ (hp y), mul_one]
  have h₂ (y : spa d.S.plus) : 1 ≤ y.val.valuation z ↔
      (t.spaComap y).val.valuation b ≤ (t.spaComap y).val.valuation u := by
    rw [Pair.Hom.spaComap_val, valuation_le_iff, comap_vle, ← valuation_le_iff, ← hz,
      map_mul _ (t.toRingHom b) z,
      ← mul_le_mul_iff_right₀ (hp y), mul_one]
  obtain ⟨h₃, h₄, h₅⟩ := domains a.S.plus h u
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [h₃]
    exact him _ _ h₁
  · rw [h₄]
    exact him _ _ h₂
  · rw [h₅]
    apply him
    intro y
    rw [le_antisymm_iff, h₁, h₂, ← le_antisymm_iff]

end AffineOpen
end ScottishTwentyFive.Eventual.Rigid
end
