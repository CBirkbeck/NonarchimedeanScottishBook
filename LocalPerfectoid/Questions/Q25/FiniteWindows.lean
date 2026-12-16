module
public import LocalPerfectoid.Questions.Q25.GoodLocus
public import LocalPerfectoid.Questions.Q25.TowerCover
public import LocalPerfectoid.Questions.Q25.SeparateCovers

/-! # A test on a finite cover of the base space -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

set_option maxHeartbeats 1800000

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}


variable (F : X ⟶ X) (p : ℕ) [Fact p.Prime]

/-- In particular the endomorphism need not be surjective. -/
theorem good_everywhere [CompactSpace X] (hp : HasParameters X p)
    (hf : TowerCover F) (hw : WindowTest F p) (x : X) : x ∈ goodLocus F p := by
  have : CompactSpace (Paths F.base) := hf.compact
  obtain ⟨s,hV,hs⟩ := hf.finite
  have aux (b : ↥s) :
      ∃ k : ℕ, ∀ y : X, F.base^[k] y ∈ b.val → F.base^[k] y ∈ goodLocus F p := by
    obtain ⟨a,he⟩ := (affine_preimages_iff F b.val).mp (hV b.val b.property)
    simpa only [zero_add] using affine_cofinal F b.val a he 0 (goodLocus F p)
      (fun z _ ↦ good_first F p hp hw z)
  choose k hk using aux
  let N := Finset.univ.sup k
  obtain ⟨b,hb,hx⟩ := hs (F.base^[N] x)
  let b' : ↥s := ⟨b,hb⟩
  have hle : k b' ≤ N := Finset.le_sup (Finset.mem_univ _)
  have he : F.base^[N] x = F.base^[k b'] (F.base^[N - k b'] x) := by
    rw [←Function.iterate_add_apply,Nat.add_sub_of_le hle]
  apply good_back_iterate F p hp x N
  rw [he] at hx ⊢
  exact hk b' _ hx

/-- Only the original affinoids and their full inverse images occur.
Each congruence must be witnessed at a finite level, which may depend on
the element being tested. -/
def FiniteWindowCover (F : X ⟶ X) (p : ℕ) : Prop :=
  ∃ s : Finset (Opens X), (∀ V ∈ s, GoodWindow F p V) ∧ ∀ x : X, ∃ V ∈ s, x ∈ V

theorem finite_iff_windows [CompactSpace X]
    (hp : HasParameters X p) (hf : TowerCover F) :
    FiniteWindowCover F p ↔ WindowTest F p := by
  classical
  constructor
  · rintro ⟨s,hg,hs⟩ z
    obtain ⟨V,hV,hz⟩ := hs (z.val 0)
    exact ⟨0,V,hz,hg _ hV⟩
  intro hw
  let I := {V : Opens X // GoodWindow F p V}
  have h : Set.univ ⊆ ⋃ V : I, (V.val : Set X) := by
    intro x _
    obtain ⟨V,hx,hV⟩ := (mem_goodLocus F p x).mp (good_everywhere F p hp hf hw x)
    exact Set.mem_iUnion.mpr ⟨⟨V,hV⟩,hx⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun V : I ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) h
  refine ⟨s.image Subtype.val,?_,fun x ↦ ?_⟩
  · intro V hV
    obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
    exact W.property
  obtain ⟨V,hV⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hV',hx⟩ := Set.mem_iUnion.mp hV
  exact ⟨V.val,Finset.mem_image.mpr ⟨V,hV',rfl⟩,hx⟩

theorem finite_windows_iff [CompactSpace X] (hX : isSheafy X)
    (hp : HasParameters X p) (hf : TowerCover F) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      FiniteWindowCover F p :=
  (window_iff p hX hp hf).trans (finite_iff_windows F p hp hf).symm

theorem model_iff_windows {Y : PreAdicSpace.{0}} (T : PathCone F Y)
    (hX : isSheafy X) (hp : HasParameters X p) (hf : TowerCover F)
    (hY : isSheafy Y) (ht : TildeCover T) (hu : StableOpens Y) :
    IsPerfectoidSpace p Y ↔ WindowTest F p :=
  (StableOpens.perfect_iff_exists T p hX hf.affine hY ht hu).trans (window_iff p hX hp hf)

end ScottishTwentyFive.Eventual.Rigid
end
