module
public import LocalPerfectoid.Questions.Q25.StrongChart

/-! # The geometry of a binary cut from the three chart maps -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq

namespace AffineOpen
variable {X : PreAdicSpace.{0}} (a : AffineOpen X)

theorem binary_charts (f : a.B) {B C D : Type}
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T2Space C]
    [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D]
    [hB : IsStronglyNoetherian B] [hC : IsStronglyNoetherian C] [hD : IsStronglyNoetherian D]
    {i : a.B →+* B} {j : a.B →+* C} {k : a.B →+* D} {u : B →+* D} {w : C →+* D}
    (hi : ChartOn a i {x : spa a.S.plus | x.val.valuation f ≤ 1})
    (hj : ChartOn a j {x : spa a.S.plus | 1 ≤ x.val.valuation f})
    (hk : ChartOn a k {x : spa a.S.plus | x.val.valuation f = 1})
    (hu : ∀ g : B →+* D, Continuous g → g.comp i = k → g = u)
    (hw : ∀ g : C →+* D, Continuous g → g.comp j = k → g = w)
    (he : Effective i j u w) :
    ∃ (b c d : AffineOpen X) (_ : IsStronglyNoetherian b.B)
      (_ : IsStronglyNoetherian c.B) (_ : IsStronglyNoetherian d.B)
      (l : b.A ⟶ a.A) (r : c.A ⟶ a.A) (p : d.A ⟶ b.A) (q : d.A ⟶ c.A),
      IsOpenImmersion l ∧ IsOpenImmersion r ∧ IsOpenImmersion p ∧ IsOpenImmersion q ∧
        l ≫ a.j = b.j ∧ r ≫ a.j = c.j ∧ p ≫ b.j = d.j ∧ q ≫ c.j = d.j ∧
          p ≫ l = q ≫ r ∧
          Set.range l.base = {x : spa a.S.plus | x.val.valuation f ≤ 1} ∧
          Set.range r.base = {x : spa a.S.plus | 1 ≤ x.val.valuation f} ∧
          Set.range (p ≫ l).base = {x : spa a.S.plus | x.val.valuation f = 1} ∧
          Effective (a.pull b l).toRingHom (a.pull c r).toRingHom
            (b.pull d p).toRingHom (c.pull d q).toRingHom := by
  obtain ⟨S, hS, Q, hQ, l, il, hl, el⟩ := hi
  obtain ⟨T, hT, R, hR, r, ir, hr, er⟩ := hj
  obtain ⟨U, hU, M, hM, v, iv, hv, ev⟩ := hk
  let b : AffineOpen X := {
    B := B, S := S, hS := hS, Q := Q, hQ := hQ, j := l ≫ a.j, hj := inferInstance }
  let c : AffineOpen X := {
    B := C, S := T, hS := hT, Q := R, hQ := hR, j := r ≫ a.j, hj := inferInstance }
  let d : AffineOpen X := {
    B := D, S := U, hS := hU, Q := M, hQ := hM, j := v ≫ a.j, hj := inferInstance }
  have hlv : Set.range v.base ⊆ Set.range l.base := by
    rw [hv, hl]
    exact fun _ h ↦ le_of_eq h
  have hrv : Set.range v.base ⊆ Set.range r.base := by
    rw [hv, hr]
    exact fun _ h ↦ ge_of_eq h
  let p := IsOpenImmersion.lift l v hlv
  let q := IsOpenImmersion.lift r v hrv
  have hpl : p ≫ l = v := IsOpenImmersion.lift_fac _ _ _
  have hqr : q ≫ r = v := IsOpenImmersion.lift_fac _ _ _
  refine ⟨b, c, d, hB, hC, hD, l, r, p, q, il, ir, IsOpenImmersion.isOpenImmersion_lift _ _ _,
    IsOpenImmersion.isOpenImmersion_lift _ _ _, rfl, rfl, ?_, ?_, hpl.trans hqr.symm,
    hl, hr, ?_, ?_⟩
  · change p ≫ l ≫ a.j = v ≫ a.j
    rw [← Category.assoc, hpl]
  · change q ≫ r ≫ a.j = v ≫ a.j
    rw [← Category.assoc, hqr]
  · rw [hpl, hv]
  · change (a.pull b l).toRingHom = i at el
    change (a.pull c r).toRingHom = j at er
    change (a.pull d v).toRingHom = k at ev
    have ep : (b.pull d p).toRingHom = u :=
      hu _ (b.pull d p).continuous_toRingHom (by
        rw [← el, nested_pull a b d l v p hpl, ev])
    have eq : (c.pull d q).toRingHom = w :=
      hw _ (c.pull d q).continuous_toRingHom (by
        rw [← er, nested_pull a c d r v q hqr, ev])
    rw [el, er, ep, eq]
    exact he

end AffineOpen
end ScottishTwentyFive.Eventual.Rigid
end
