module
public import LocalPerfectoid.Questions.Q25.WindowCriterion

/-! # From a path cover to a cover on the original space -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

variable (F : X ⟶ X) (p : ℕ) [Fact p.Prime]

def goodLocus (F : X ⟶ X) (p : ℕ) : Opens X :=
  ⨆ V : {W : Opens X // GoodWindow F p W}, V.val

omit [Fact p.Prime] in
theorem mem_goodLocus (x : X) :
    x ∈ goodLocus F p ↔ ∃ V : Opens X, x ∈ V ∧ GoodWindow F p V := by
  rw [goodLocus, Opens.mem_iSup]
  exact ⟨fun ⟨V, h⟩ ↦ ⟨V.val, h, V.property⟩, fun ⟨V, h, hV⟩ ↦ ⟨⟨V, hV⟩, h⟩⟩

theorem good_back (hp : HasParameters X p) (x : X)
    (hx : F.base x ∈ goodLocus F p) : x ∈ goodLocus F p := by
  obtain ⟨V, hx, a, ha, v, hv, hd, hr⟩ := (mem_goodLocus F p _).mp hx
  have hV : GoodWindow F p V := ⟨a, ha, v, hv, hd, hr⟩
  let W := (Opens.map F.base).obj V
  have hW : AffinePreimages F W := by
    apply (affine_preimages_iff F W).mpr
    refine ⟨fun i ↦ a (i + 1), fun i ↦ ?_⟩
    rw [ha]
    ext y
    exact iff_of_eq (congrArg (· ∈ V) (Function.iterate_succ_apply' F.base i y))
  apply (mem_goodLocus F p x).mpr
  refine ⟨W, hx, good_of_chart p hp hW 1 ?_⟩
  obtain ⟨c, hc⟩ := hV.chart p 0
  refine ⟨c, hc.trans ?_⟩
  ext z
  change z.val 0 ∈ V ↔ F.base (z.val 1) ∈ V
  rw [z.property 0]

theorem good_back_iterate (hp : HasParameters X p) (x : X) (k : ℕ)
    (hx : F.base^[k] x ∈ goodLocus F p) : x ∈ goodLocus F p := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hx
    exact ih (good_back F p hp _ hx)

theorem good_first [CompactSpace (Paths F.base)] (hp : HasParameters X p)
    (hw : WindowTest F p) (z : Paths F.base) : z.val 0 ∈ goodLocus F p := by
  let U : ℕ → Set (Paths F.base) := fun n ↦ {y | y.val n ∈ goodLocus F p}
  have hU (n) : IsOpen (U n) := (goodLocus F p).isOpen.preimage
    ((continuous_apply n).comp (show Continuous (fun x : Paths F.base ↦ x.val)
      from continuous_subtypeVal))
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n y hy
    apply good_back F p hp
    rw [y.property]
    exact hy
  have hc : Set.univ ⊆ ⋃ n, U n := by
    intro y _
    obtain ⟨n, V, hy, hV⟩ := hw y
    exact Set.mem_iUnion.mpr ⟨n, (mem_goodLocus F p _).mpr ⟨V, hy, hV⟩⟩
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hU hc hm.directed_le
  have h : ∀ y : Paths F.base, y.val n ∈ goodLocus F p := fun y ↦ hn (Set.mem_univ y)
  clear hn
  induction n with
  | zero => exact h z
  | succ n ih =>
    apply ih
    intro y
    have hh : F.base (y.val (n + 1)) ∈ goodLocus F p := h ((forgetFirst F).symm y)
    rwa [y.property] at hh

end ScottishTwentyFive.Eventual.Rigid
end
