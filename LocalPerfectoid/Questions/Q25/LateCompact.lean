module
public import LocalPerfectoid.Questions.Q25.LateWindow
public import LocalPerfectoid.Questions.Q25.FiniteWindows

/-! # A finite base cover with parameters appearing at later stages -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} (F : X ⟶ X) (p : ℕ) [Fact p.Prime]

def lateLocus (F : X ⟶ X) (p : ℕ) : Opens X :=
  ⨆ V : {W : Opens X // LateWindow F p W}, V.val

omit [Fact p.Prime] in
theorem mem_lateLocus (x : X) :
    x ∈ lateLocus F p ↔ ∃ V : Opens X, x ∈ V ∧ LateWindow F p V := by
  rw [lateLocus, Opens.mem_iSup]
  exact ⟨fun ⟨V, h⟩ ↦ ⟨V.val, h, V.property⟩, fun ⟨V, h, hV⟩ ↦ ⟨⟨V, hV⟩, h⟩⟩

/-- Pulling back a chart shifts its cylinder by one level. -/
theorem LateWindow.pull (V : Opens X) (hV : LateWindow F p V) :
    LateWindow F p ((Opens.map F.base).obj V) := by
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV.affine
  let W := (Opens.map F.base).obj V
  have hW : AffinePreimages F W := by
    apply (affine_preimages_iff F W).mpr
    refine ⟨fun i ↦ a (i + 1), fun i ↦ ?_⟩
    rw [ha]
    ext y
    exact iff_of_eq (congrArg (· ∈ V) (Function.iterate_succ_apply' F.base i y))
  apply late_of_chart p hW 1
  obtain ⟨c, hc⟩ := hV.chart p 0
  refine ⟨c, hc.trans ?_⟩
  ext z
  change z.val 0 ∈ V ↔ F.base (z.val 1) ∈ V
  rw [z.property 0]

theorem late_back (x : X)
    (hx : F.base x ∈ lateLocus F p) : x ∈ lateLocus F p := by
  obtain ⟨V, hx, hV⟩ := (mem_lateLocus F p _).mp hx
  exact (mem_lateLocus F p x).mpr ⟨_, hx, LateWindow.pull F p V hV⟩

theorem late_back_iterate (x : X) (k : ℕ)
    (hx : F.base^[k] x ∈ lateLocus F p) : x ∈ lateLocus F p := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hx
    exact ih (late_back F p _ hx)

theorem late_first [CompactSpace (Paths F.base)]
    (hw : LateTest F p) (z : Paths F.base) : z.val 0 ∈ lateLocus F p := by
  let U : ℕ → Set (Paths F.base) := fun n ↦ {y | y.val n ∈ lateLocus F p}
  have hU (n) : IsOpen (U n) := (lateLocus F p).isOpen.preimage
    ((continuous_apply n).comp (show Continuous (fun x : Paths F.base ↦ x.val)
      from continuous_subtypeVal))
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n y hy
    apply late_back F p
    rw [y.property]
    exact hy
  have hc : Set.univ ⊆ ⋃ n, U n := by
    intro y _
    obtain ⟨n, V, hy, hV⟩ := hw y
    exact Set.mem_iUnion.mpr ⟨n, (mem_lateLocus F p _).mpr ⟨V, hy, hV⟩⟩
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hU hc hm.directed_le
  have h : ∀ y : Paths F.base, y.val n ∈ lateLocus F p := fun y ↦ hn (Set.mem_univ y)
  clear hn
  induction n with
  | zero => exact h z
  | succ n ih =>
    apply ih
    intro y
    have hh : F.base (y.val (n + 1)) ∈ lateLocus F p := h ((forgetFirst F).symm y)
    rwa [y.property] at hh

/-- In particular the endomorphism need not be surjective. -/
theorem late_everywhere [CompactSpace X]
    (hf : TowerCover F) (hw : LateTest F p) (x : X) : x ∈ lateLocus F p := by
  have : CompactSpace (Paths F.base) := hf.compact
  obtain ⟨s, hV, hs⟩ := hf.finite
  have aux (b : ↥s) :
      ∃ k : ℕ, ∀ y : X, F.base^[k] y ∈ b.val → F.base^[k] y ∈ lateLocus F p := by
    obtain ⟨a, he⟩ := (affine_preimages_iff F b.val).mp (hV b.val b.property)
    simpa only [zero_add] using affine_cofinal F b.val a he 0 (lateLocus F p)
      (fun z _ ↦ late_first F p hw z)
  choose k hk using aux
  let N := Finset.univ.sup k
  obtain ⟨b, hb, hx⟩ := hs (F.base^[N] x)
  let b' : ↥s := ⟨b, hb⟩
  have hle : k b' ≤ N := Finset.le_sup (Finset.mem_univ _)
  have he : F.base^[N] x = F.base^[k b'] (F.base^[N - k b'] x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
  apply late_back_iterate F p x N
  rw [he] at hx ⊢
  exact hk b' _ hx

/-- Only the original affinoids and their full inverse images occur.
Each window may use a parameter on a different finite level. The level
witnessing a congruence can also depend on the element being tested. -/
def FiniteLateCover (F : X ⟶ X) (p : ℕ) : Prop :=
  ∃ s : Finset (Opens X), (∀ V ∈ s, LateWindow F p V) ∧ ∀ x : X, ∃ V ∈ s, x ∈ V

theorem finite_iff_late [CompactSpace X]
    (hf : TowerCover F) :
    FiniteLateCover F p ↔ LateTest F p := by
  classical
  constructor
  · rintro ⟨s, hg, hs⟩ z
    obtain ⟨V, hV, hz⟩ := hs (z.val 0)
    exact ⟨0, V, hz, hg _ hV⟩
  intro hw
  let I := {V : Opens X // LateWindow F p V}
  have h : Set.univ ⊆ ⋃ V : I, (V.val : Set X) := by
    intro x _
    obtain ⟨V, hx, hV⟩ := (mem_lateLocus F p x).mp (late_everywhere F p hf hw x)
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun V : I ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) h
  refine ⟨s.image Subtype.val, ?_, fun x ↦ ?_⟩
  · intro V hV
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
    exact W.property
  obtain ⟨V, hV⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hV', hx⟩ := Set.mem_iUnion.mp hV
  exact ⟨V.val, Finset.mem_image.mpr ⟨V, hV', rfl⟩, hx⟩

theorem finite_late_iff [CompactSpace X] (hX : isSheafy X)
    (hf : TowerCover F) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      FiniteLateCover F p :=
  (late_iff p hX hf).trans (finite_iff_late F p hf).symm

end ScottishTwentyFive.Eventual.Rigid
end
