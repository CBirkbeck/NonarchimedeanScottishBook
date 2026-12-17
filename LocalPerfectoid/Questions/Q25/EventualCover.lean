module
public import LocalPerfectoid.Questions.Q25.IntrinsicDynamics

/-! # A criterion on the original space without quantifying over paths -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

/-- For each quasicompact subset, at every sufficiently late level its
inverse image is covered by finitely many opens satisfying the test.
The opens lie in the original space. -/
def EventuallyCovered (F : X ⟶ X) (test : Opens X → Prop) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ N : ℕ, ∀ n ≥ N, ∃ s : Finset (Opens X),
    (∀ V ∈ s, test V) ∧ ∀ x : X, F.base^[n] x ∈ K → ∃ V ∈ s, x ∈ V

variable (F : X ⟶ X) (p : ℕ) [Fact p.Prime]

theorem late_over_affinoid (hw : LateTest F p) (V : Opens X) (hV : AffinePreimages F V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, F.base^[n] x ∈ V → x ∈ lateLocus F p := by
  let U : ℕ → Set (Paths F.base) := fun n ↦ {z | z.val n ∈ lateLocus F p}
  have hU (n) : IsOpen (U n) := (lateLocus F p).isOpen.preimage
    ((continuous_apply n).comp (show Continuous (fun z : Paths F.base ↦ z.val)
      from continuous_subtypeVal))
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n z hz
    apply late_back F p
    rw [z.property]
    exact hz
  have hc : {z : Paths F.base | z.val 0 ∈ V} ⊆ ⋃ n, U n := by
    intro z _
    obtain ⟨n, W, hz, hW⟩ := hw z
    exact Set.mem_iUnion.mpr ⟨n, (mem_lateLocus F p _).mpr ⟨W, hz, hW⟩⟩
  obtain ⟨n, hn⟩ := (compact_affine_cylinder F V hV).elim_directed_cover U hU hc hm.directed_le
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  obtain ⟨k, hk⟩ := affine_cofinal F V a ha n (lateLocus F p) (fun _ hz ↦ hn hz)
  refine ⟨n + k, fun m h x hx ↦ ?_⟩
  apply late_back_iterate F p x (m - (n + k))
  apply late_back_iterate F p _ k
  apply hk
  rwa [← Function.iterate_add_apply, Nat.add_sub_of_le h]

theorem eventually_covered (hf : TowerCover F) (hw : LateTest F p) :
    EventuallyCovered F (LateWindow F p) := by
  classical
  intro K hK
  let A := {V : Opens X // AffinePreimages F V}
  have hcov : K ⊆ ⋃ V : A, (V.val : Set X) := by
    intro x _
    obtain ⟨V, hx, hV⟩ := hf x
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hx⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun V ↦ V.val.isOpen) hcov
  choose m hm using fun V : ↥s ↦ late_over_affinoid F p hw V.val.val V.val.property
  refine ⟨Finset.univ.sup m, fun n hn ↦ ?_⟩
  let W (V : ↥s) := {x : X | F.base^[n] x ∈ V.val.val}
  have hW (V : ↥s) : IsCompact (W V) := by
    obtain ⟨a, ha⟩ := (affine_preimages_iff F _).mp V.val.property
    rw [show W V = Set.range (a n).j.base from (ha n).symm]
    let j : spa (a n).S.plus → X := (a n).j.base
    have hj : Continuous j := (a n).j.isOpenEmbedding.continuous
    have hj' : IsCompact (Set.range j) := isCompact_range hj
    exact hj'
  let I := {U : Opens X // LateWindow F p U}
  have h : (⋃ V, W V) ⊆ ⋃ U : I, (U.val : Set X) := by
    intro x hx
    obtain ⟨V, hV⟩ := Set.mem_iUnion.mp hx
    have hle : m V ≤ n := (Finset.le_sup (Finset.mem_univ _)).trans hn
    obtain ⟨U, hx, hU⟩ := (mem_lateLocus F p x).mp (hm V n hle x hV)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
  obtain ⟨t, ht⟩ := (isCompact_iUnion hW).elim_finite_subcover _ (fun U ↦ U.val.isOpen) h
  refine ⟨t.image Subtype.val, ?_, fun x hx ↦ ?_⟩
  · intro U hU
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU
    exact V.property
  obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (hs hx)
  have hw' : x ∈ ⋃ V, W V := Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hx⟩
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (ht hw')
  exact ⟨U.val, Finset.mem_image.mpr ⟨U, hU, rfl⟩, hx⟩

omit [Fact p.Prime] in
theorem late_of_singletons
    (h : ∀ y : X, ∃ n : ℕ, ∀ x : X, F.base^[n] x = y → x ∈ lateLocus F p) :
    LateTest F p := by
  intro z
  obtain ⟨n, hn⟩ := h (z.val 0)
  have he : F.base^[n] (z.val n) = z.val 0 := by simpa using rewind F.base z 0 n (Nat.zero_le _)
  exact ⟨n, (mem_lateLocus F p _).mp (hn _ he)⟩

theorem late_iff_eventually_covered (hf : TowerCover F) :
    LateTest F p ↔ EventuallyCovered F (LateWindow F p) := by
  refine ⟨eventually_covered F p hf, fun h ↦ late_of_singletons F p ?_⟩
  intro y
  obtain ⟨n, hn⟩ := h {y} isCompact_singleton
  obtain ⟨s, hs, hs'⟩ := hn n le_rfl
  refine ⟨n, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hu⟩ := hs' x hx
  exact (mem_lateLocus F p x).mpr ⟨U, hu, hs _ hU⟩

theorem late_iff_fibres (hf : TowerCover F) :
    LateTest F p ↔ ∀ y : X, ∃ n : ℕ, ∀ x : X, F.base^[n] x = y →
      ∃ V : Opens X, x ∈ V ∧ LateWindow F p V := by
  simp only [← mem_lateLocus]
  refine ⟨fun h y ↦ ?_, late_of_singletons F p⟩
  obtain ⟨V, hy, hV⟩ := hf y
  obtain ⟨n, hn⟩ := late_over_affinoid F p h V hV
  exact ⟨n, fun x hx ↦ hn n le_rfl x (hx.symm ▸ hy)⟩

variable {Z : AdicSpace.{0}} (f : Z ⟶ Z) (hx : Z.IsLocallyNoetherianAnalytic)
    (hf : AdicSpace.IsFinite f)

include hx hf

/-- No global compactness and no infinite paths in the criterion. -/
theorem problem25_fibres :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∀ y : Z.obj, ∃ n : ℕ, ∀ x : Z.obj, f.hom.base^[n] x = y →
        ∃ V : Opens Z.obj, x ∈ V ∧ LateWindow f.hom p V :=
  (problem25_intrinsic f hx hf p).trans (late_iff_fibres _ p (finite_towerCover f hx hf))

theorem problem25_eventually :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      EventuallyCovered f.hom (LateWindow f.hom p) :=
  (problem25_intrinsic f hx hf p).trans
    (late_iff_eventually_covered _ p (finite_towerCover f hx hf))

theorem problem25_eventually_trace :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      EventuallyCovered f.hom (TraceWindow f.hom p) := by
  simp only [problem25_eventually p f hx hf, EventuallyCovered, late_iff_trace_window]

theorem problem25_fibre_trace :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∀ y : Z.obj, ∃ n : ℕ, ∀ x : Z.obj, f.hom.base^[n] x = y →
        ∃ V : Opens Z.obj, x ∈ V ∧ TraceWindow f.hom p V := by
  simp only [problem25_fibres p f hx hf, late_iff_trace_window]

/-- In particular the prescribed-model test requires no prior assumption
of global quasicompactness or stability on the model. -/
theorem problem25_prescribed_fibres {Y : PreAdicSpace.{0}} (T : PathCone f.hom Y)
    (ht : ScholzeWeinsteinCover T) :
    IsPerfectoidSpace p Y ↔ isSheafy Y ∧ StableOpens Y ∧
      ∀ y : Z.obj, ∃ n : ℕ, ∀ x : Z.obj, f.hom.base^[n] x = y →
        ∃ V : Opens Z.obj, x ∈ V ∧ LateWindow f.hom p V := by
  rw [problem25_prescribed f hx hf p T ht, late_iff_fibres _ p (finite_towerCover f hx hf)]

end ScottishTwentyFive.Eventual.Rigid
end
