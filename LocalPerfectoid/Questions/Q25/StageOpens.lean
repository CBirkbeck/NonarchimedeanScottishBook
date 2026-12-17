module

public import LocalPerfectoid.Questions.Q25.ColimitImages

/-! # The diagram of finite-level affinoid factorizations -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y) (w : Z ⟶ Y)

/-- Small indexing type. The presentation of an open affinoid is
irrelevant and a map through an open immersion is unique. -/
structure StageOpen where
  i : ℕ
  U : Opens X
  affinoid : ∃ a : AffineOpen X, a.U = U
  inside : Set.range (w ≫ T.level i).base ⊆ (U : Set X)

namespace StageOpen
variable {T w}

def chart (a : StageOpen T w) : AffineOpen X := a.affinoid.choose

theorem range_chart (a : StageOpen T w) : Set.range a.chart.j.base = (a.U : Set X) :=
  congrArg (fun V : Opens X ↦ (V : Set X)) a.affinoid.choose_spec

def factor (a : StageOpen T w) : Z ⟶ a.chart.A :=
  IsOpenImmersion.lift a.chart.j (w ≫ T.level a.i) (a.range_chart.symm ▸ a.inside)

theorem factor_chart (a : StageOpen T w) : a.factor ≫ a.chart.j = w ≫ T.level a.i :=
  IsOpenImmersion.lift_fac _ _ _

private theorem iter_add (i j : ℕ) :
    iterateMap F (i + j) = iterateMap F i ≫ iterateMap F j := by
  induction i with
  | zero => rw [Nat.zero_add, iterateMap, Category.id_comp]
  | succ i ih => rw [Nat.succ_add, iterateMap, ih, iterateMap, Category.assoc]

/-- Refinement by advancing the level and shrinking the open. The
factorization witness, when it exists, is unique by monicity. -/
instance order : Preorder (StageOpen T w) where
  le a b := a.i ≤ b.i ∧ ∃ l : b.chart.A ⟶ a.chart.A,
    l ≫ a.chart.j = b.chart.j ≫ iterateMap F (b.i - a.i)
  le_refl a := ⟨le_rfl, 𝟙 _, by rw [Nat.sub_self, iterateMap, Category.id_comp, Category.comp_id]⟩
  le_trans a b c := by
    rintro ⟨hab, l, hl⟩ ⟨hbc, k, hk⟩
    refine ⟨hab.trans hbc, k ≫ l, ?_⟩
    rw [Category.assoc, hl, ← Category.assoc, hk, Category.assoc, ← iter_add,
      Nat.sub_add_sub_cancel hbc hab]

variable {a b c : StageOpen T w}

def restriction (h : a ≤ b) : b.chart.A ⟶ a.chart.A := h.2.choose

theorem restriction_chart (h : a ≤ b) :
    restriction h ≫ a.chart.j = b.chart.j ≫ iterateMap F (b.i - a.i) := h.2.choose_spec

theorem restriction_refl (a : StageOpen T w) : restriction (le_refl a) = 𝟙 _ := by
  apply (cancel_mono a.chart.j).mp
  rw [restriction_chart, Nat.sub_self, iterateMap, Category.comp_id, Category.id_comp]

theorem restriction_trans (h : a ≤ b) (k : b ≤ c) :
    restriction (h.trans k) = restriction k ≫ restriction h := by
  apply (cancel_mono a.chart.j).mp
  rw [restriction_chart, Category.assoc, restriction_chart, ← Category.assoc, restriction_chart,
    Category.assoc, ← iter_add, Nat.sub_add_sub_cancel k.1 h.1]

theorem factor_restrict (h : a ≤ b) :
    b.factor ≫ restriction h = a.factor := by
  apply (cancel_mono a.chart.j).mp
  rw [Category.assoc, restriction_chart, ← Category.assoc, factor_chart, factor_chart,
    Category.assoc]
  have e := T.advance a.i (b.i - a.i)
  rw [Nat.add_sub_of_le h.1] at e
  rw [e]

end StageOpen
end ScottishTwentyFive.Eventual.Rigid
end
