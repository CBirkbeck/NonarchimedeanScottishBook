module
public import LocalPerfectoid.Questions.Q25.EventualCover

/-! # Testing on rational covers in the full inverse image of any affinoid -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

variable (F : X ⟶ X) (p : ℕ) [Fact p.Prime]

def RationalInChart (a : AffineOpen X) (W : Opens X) : Prop :=
  ∃ U ∈ spaRationalOpens a.S.plus, (W : Set X) = a.j.base '' (U : Set (spa a.S.plus))

def rationalLocus (F : X ⟶ X) (p : ℕ) (a : AffineOpen X) : Opens X :=
  ⨆ W : {W : Opens X // RationalInChart a W ∧ LateWindow F p W}, W.val

omit [Fact p.Prime] in
theorem mem_rationalLocus (a : AffineOpen X) (x : X) :
    x ∈ rationalLocus F p a ↔ ∃ W : Opens X, x ∈ W ∧ RationalInChart a W ∧ LateWindow F p W := by
  rw [rationalLocus, Opens.mem_iSup]
  exact ⟨fun ⟨W, h⟩ ↦ ⟨W.val, h, W.property⟩, fun ⟨W, h, hW⟩ ↦ ⟨⟨W, hW⟩, h⟩⟩

variable (V : Opens X) (a : ℕ → AffineOpen X)
    (ha : ∀ n, Set.range (a n).j.base = {x | F.base^[n] x ∈ V})

include ha in
theorem rational_locus_step (n : ℕ) (x : X)
    (hx : F.base x ∈ rationalLocus F p (a n)) :
    x ∈ rationalLocus F p (a (n + 1)) := by
  obtain ⟨W, hx, ⟨U, hU, he⟩, hw⟩ := (mem_rationalLocus F p _ _).mp hx
  have h : Set.range (a (n + 1)).j.base = F.base ⁻¹' Set.range (a n).j.base := by
    rw [ha, ha]
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.iterate_succ_apply]
  obtain ⟨D, hD, hD'⟩ := AffineOpen.rational_image_pull F _ _ h U hU
  refine (mem_rationalLocus F p _ _).mpr ⟨_, hx, ⟨D, hD, ?_⟩, LateWindow.pull F p W hw⟩
  change F.base ⁻¹' (W : Set X) = _
  rw [he, hD']

include ha in
theorem rational_locus_iterate (n m : ℕ) (x : X)
    (hx : F.base^[m] x ∈ rationalLocus F p (a n)) :
    x ∈ rationalLocus F p (a (n + m)) := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hx
    exact rational_locus_step F p V a ha (n + m) x (ih _ hx)

include ha in
theorem rational_locus_eventually (hX : isSheafy X) (hf : TowerCover F) (hw : LateTest F p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, F.base^[n] x ∈ V → x ∈ rationalLocus F p (a n) := by
  have hV := (affine_preimages_iff F V).mpr ⟨a, ha⟩
  obtain ⟨Y, T, ht, hY⟩ := (late_iff p hX hf).mpr hw
  let U : ℕ → Set (Paths F.base) := fun n ↦ {z | z.val n ∈ rationalLocus F p (a n)}
  have hU (n) : IsOpen (U n) := (rationalLocus F p (a n)).isOpen.preimage
    ((continuous_apply n).comp (show Continuous (fun z : Paths F.base ↦ z.val)
      from continuous_subtypeVal))
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n z hz
    apply rational_locus_step F p V a ha
    rw [z.property]
    exact hz
  have hc : {z : Paths F.base | z.val 0 ∈ V} ⊆ ⋃ n, U n := by
    intro z hz
    obtain ⟨n, hn⟩ := window_eventually p hX (local_basis_of_tilde p T hX ht hY)
      V z hz ⊤ (Opens.mem_top _)
    obtain ⟨D, hD, c, hc, _, hr⟩ := hn n le_rfl _ (a n).S (a n).Q (a n).hQ (a n).j (ha n)
    obtain ⟨W, hW, hW'⟩ := rational_preimages F V hV n (a n) (ha n) D hD
    rw [← hW] at hr
    rw [hr] at hc
    exact Set.mem_iUnion.mpr ⟨n, (mem_rationalLocus F p _ _).mpr
      ⟨W, hc, ⟨D, hD, hW⟩, late_of_chart p hW' n ⟨c, hr⟩⟩⟩
  obtain ⟨n, hn⟩ := (compact_affine_cylinder F V hV).elim_directed_cover U hU hc hm.directed_le
  obtain ⟨k, hk⟩ := affine_cofinal F V a ha n (rationalLocus F p (a n)) (fun _ hz ↦ hn hz)
  refine ⟨n + k, fun m h x hx ↦ ?_⟩
  have he : n + (k + (m - (n + k))) = m := by omega
  have hy : F.base^[k + (m - (n + k))] x ∈ rationalLocus F p (a n) := by
    rw [Function.iterate_add_apply]
    apply hk
    rwa [← Function.iterate_add_apply, Nat.add_sub_of_le h]
  simpa only [he] using rational_locus_iterate F p V a ha n _ x hy

/-- Every sufficiently late inverse image has a finite rational cover
inside its given presentation. -/
def RationalCoverAt (F : X ⟶ X) (test : Opens X → Prop) (V : Opens X) : Prop :=
  ∀ a : ℕ → AffineOpen X, (∀ n, Set.range (a n).j.base = {x | F.base^[n] x ∈ V}) →
    ∃ N : ℕ, ∀ n ≥ N, ∃ s : Finset (Opens X), (∀ W ∈ s, RationalInChart (a n) W ∧ test W) ∧
      ∀ x : X, F.base^[n] x ∈ V → ∃ W ∈ s, x ∈ W

theorem rational_cover_at (hX : isSheafy X) (hf : TowerCover F) (hw : LateTest F p) :
    RationalCoverAt F (LateWindow F p) V := by
  classical
  intro b hb
  obtain ⟨N, hN⟩ := rational_locus_eventually F p V b hb hX hf hw
  refine ⟨N, fun n hn ↦ ?_⟩
  let I := {W : Opens X // RationalInChart (b n) W ∧ LateWindow F p W}
  let C := {x : X | F.base^[n] x ∈ V}
  have hc : IsCompact C := by
    let j : spa (b n).S.plus → X := (b n).j.base
    have hj : Continuous j := (b n).j.isOpenEmbedding.continuous
    have h : IsCompact (Set.range j) := isCompact_range hj
    rwa [show C = Set.range j from (hb n).symm]
  have h : C ⊆ ⋃ W : I, (W.val : Set X) := by
    intro x hx
    obtain ⟨W, hx, hw⟩ := (mem_rationalLocus F p _ _).mp (hN n hn x hx)
    exact Set.mem_iUnion.mpr ⟨⟨W, hw⟩, hx⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover _ (fun W ↦ W.val.isOpen) h
  refine ⟨s.image Subtype.val, ?_, fun x hx ↦ ?_⟩
  · intro W hW
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hW
    exact U.property
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨U.val, Finset.mem_image.mpr ⟨U, hU, rfl⟩, hx⟩

omit [Fact p.Prime] in
theorem late_of_rational_cover
    (hc : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ AffinePreimages F U ∧
      RationalCoverAt F (LateWindow F p) U) : LateTest F p := by
  intro z
  obtain ⟨U, hz, hU, h⟩ := hc (z.val 0)
  obtain ⟨b, hb⟩ := (affine_preimages_iff F U).mp hU
  obtain ⟨n, hn⟩ := h b hb
  obtain ⟨s, hs, hs'⟩ := hn n le_rfl
  obtain ⟨W, hW, hw⟩ := hs' (z.val n) (by rwa [path_at_zero (F := F)])
  exact ⟨n, W, hw, (hs _ hW).2⟩

variable {Z : AdicSpace.{0}} (f : Z ⟶ Z) (hx : Z.IsLocallyNoetherianAnalytic)
    (hf : AdicSpace.IsFinite f)

include hx hf

/-- Test on any given cover by strongly noetherian affinoids. There is
no quasicompactness condition on the whole space or uniform bound
over the different members of this cover. -/
theorem problem25_rational_on (𝒱 : Set (AffineOpen Z.obj))
    (hs : ∀ b ∈ 𝒱, IsStronglyNoetherian b.B)
    (hc : ∀ x : Z.obj, ∃ b ∈ 𝒱, x ∈ b.U) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∀ b ∈ 𝒱, RationalCoverAt f.hom (LateWindow f.hom p) b.U := by
  rw [problem25_intrinsic f hx hf p]
  constructor
  · exact fun hw b _ ↦ rational_cover_at _ p b.U Z.property.isSheafy (finite_towerCover f hx hf) hw
  intro h
  apply late_of_rational_cover
  intro x
  obtain ⟨b, hb, hx⟩ := hc x
  have := hs b hb
  obtain ⟨a, _, _, ha, _⟩ := FiniteOn.tower f.hom (fun c _ ↦ finite_on_strong f hf c) b
  exact ⟨b.U, hx, (affine_preimages_iff f.hom b.U).mpr ⟨a, ha⟩, h b hb⟩

theorem problem25_rational :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∀ b : AffineOpen Z.obj, IsStronglyNoetherian b.B →
        RationalCoverAt f.hom (LateWindow f.hom p) b.U :=
  problem25_rational_on p f hx hf {b | IsStronglyNoetherian b.B} (fun _ h ↦ h) (strong_chart hx)

theorem problem25_rational_trace :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y),
      ScholzeWeinsteinCover T ∧ IsPerfectoidSpace p Y) ↔
      ∀ b : AffineOpen Z.obj, IsStronglyNoetherian b.B →
        RationalCoverAt f.hom (TraceWindow f.hom p) b.U := by
  simp only [problem25_rational p f hx hf, RationalCoverAt, late_iff_trace_window]

end ScottishTwentyFive.Eventual.Rigid
end
