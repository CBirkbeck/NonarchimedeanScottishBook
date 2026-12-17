module
public import LocalPerfectoid.Questions.Q25.LocalExistence

/-! # Changing the starting level of a path chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

def forgetFirst (F : X ⟶ X) : Paths F.base ≃ₜ Paths F.base where
  toFun z := ⟨fun i ↦ z.val (i + 1), fun i ↦ z.property (i + 1)⟩
  invFun z := ⟨fun i ↦ F.base (z.val i), fun i ↦ congrArg F.base (z.property i)⟩
  left_inv z := Subtype.ext (funext z.property)
  right_inv z := Subtype.ext (funext z.property)
  continuous_toFun := (continuous_pi fun i ↦
    (continuous_apply (i + 1)).comp
    (show Continuous (fun x : Paths F.base ↦ x.val) from continuous_subtypeVal)).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦ F.base.hom.continuous.comp
    ((continuous_apply i).comp
      (show Continuous (fun x : Paths F.base ↦ x.val) from continuous_subtypeVal))).subtype_mk _

/-- The earlier levels are redundant for density. -/
def PerfectPathChart.later (c : PerfectPathChart F p) : PerfectPathChart F p where
  B := c.B
  S := c.S
  hS := c.hS
  Q := c.Q
  hQ := c.hQ
  L n := c.L (n + 1)
  hc n := c.hc (n + 1)
  u := forgetFirst F ∘ c.u
  hu := (forgetFirst F).isOpenEmbedding.comp c.hu
  hl x n := c.hl x (n + 1)
  hd := c.hd.mono (Set.iUnion_mono fun i ↦ stage_subset F c.L c.hc (Nat.le_succ i))

def PerfectPathChart.earlier (c : PerfectPathChart F p) : PerfectPathChart F p where
  B := c.B
  S := c.S
  hS := c.hS
  Q := c.Q
  hQ := c.hQ
  L n := c.L n ≫ F
  hc n := by rw [c.hc]
  u := (forgetFirst F).symm ∘ c.u
  hu := (forgetFirst F).symm.isOpenEmbedding.comp c.hu
  hl x n := congrArg F.base (c.hl x n)
  hd := by
    apply c.hd.mono
    apply Set.iUnion_subset
    intro n
    exact Set.subset_iUnion_of_subset (n + 1) (by rw [c.hc])

def ChartOn (F : X ⟶ X) (p : ℕ) (V : Set X) (n : ℕ) : Prop :=
  ∃ c : PerfectPathChart F p, Set.range c.u = {t | t.val n ∈ V}

theorem chart_on_iff (V : Set X) (n : ℕ) : ChartOn F p V n ↔ ChartOn F p V 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Iff.trans ?_ ih
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c.later, ?_⟩
      change Set.range (forgetFirst F ∘ c.u) = _
      ext z
      rw [Set.range_comp, hc, (forgetFirst F).image_eq_preimage_symm]
      change F.base (z.val (n + 1)) ∈ V ↔ z.val n ∈ V
      rw [z.property]
    rintro ⟨c, hc⟩
    refine ⟨c.earlier, ?_⟩
    change Set.range ((forgetFirst F).symm ∘ c.u) = _
    rw [Set.range_comp, hc, (forgetFirst F).symm.image_eq_preimage_symm]
    rfl

end ScottishTwentyFive.Eventual.Rigid
end
