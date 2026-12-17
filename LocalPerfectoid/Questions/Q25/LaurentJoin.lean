module
public import LocalPerfectoid.Questions.Q25.BinaryFinite
public import LocalPerfectoid.Questions.Q25.LaurentCharts

/-! # Finite inverse images descend across one Laurent cover -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

namespace Binary

variable {X Y Z W U V A B C D : PreAdicSpace.{0}}

open AffineOpen

/-- A Laurent cut is effective for the actual inverse images, including the
inclusions of their overlap. No global presentation of the map is required. -/
theorem finite_laurent (h : X ⟶ Y) (hX : isSheafy X)
    (a : AffineOpen Y) [IsStronglyNoetherian a.B] (x : a.B)
    (left : ∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
      Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x ≤ 1} → FiniteOn h d)
    (right : ∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
      Set.range d.j.base = a.j.base '' {z : spa a.S.plus | 1 ≤ z.val.valuation x} → FiniteOn h d)
    (both : ∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
      Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x = 1} → FiniteOn h d) :
    FiniteOn h a := by
  classical
  obtain ⟨b, c, d, _, _, _, l, r, p, q, il, ir, ip, iq, hl, hr, hp, hq, _, hleft, hright, hboth,
    he⟩ :=
    a.laurent_charts x
  obtain ⟨L, R, _⟩ := a.laurent_loci x
  refine finite_union h a b c d l r p q hl hr hp hq ?_ ?_ ?_ ?_ he hX
    (left b ?_) (right c ?_) (both d ?_)
  · rw [hleft, hright]
    exact fun (z : spa a.S.plus) ↦ le_total (z.val.valuation x) 1
  · rw [hleft, hright, hboth]
    ext z
    exact ⟨fun h ↦ ⟨le_of_eq h, ge_of_eq h⟩, fun h ↦ le_antisymm h.1 h.2⟩
  · refine ⟨_, mem_spaRationalOpens_iff_exists_spaBasicOpen.mpr
      ⟨insert x {1}, 1, ?_, rfl⟩, hleft.trans L.symm⟩
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one]
    exact isOpen_univ
  · refine ⟨_, mem_spaRationalOpens_iff_exists_spaBasicOpen.mpr
      ⟨{1}, x, ?_, rfl⟩, hright.trans R.symm⟩
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one]
    exact isOpen_univ
  · rw [← hl]
    exact (Set.range_comp a.j.base _).trans (congrArg (Set.image a.j.base) hleft)
  · rw [← hr]
    exact (Set.range_comp a.j.base _).trans (congrArg (Set.image a.j.base) hright)
  · rw [← hp, ← hl, ← Category.assoc]
    exact (Set.range_comp a.j.base _).trans (congrArg (Set.image a.j.base) hboth)

end Binary

end ScottishTwentyFive.Eventual.Rigid
end
