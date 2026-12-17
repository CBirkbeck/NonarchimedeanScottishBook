module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section
open Set Topology Filter

namespace ScottishSixteen.Support
noncomputable section

/-!
# Problem 16. Two different quotient criteria

Write K for βℕ and F for its remainder. A continuous bijection e : L → K
may put a finer topology on K. If L is locally compact and the inverse
image of F is compact, its compact families are determined by one set J
of isolated points. This gives a classification of the possible support
ideals and of the existence of a least enlargement of a given ideal.

The geometric application to two sheets and their equalizer uses results
on diamonds outside this file. See notes/review/Problem16Advance.md.
-/

abbrev K := Ultrafilter ℕ

def pt (n : ℕ) : K := pure n

theorem pt_injective : Function.Injective pt := Ultrafilter.pure_injective

theorem pt_open (n : ℕ) : IsOpen ({pt n} : Set K) := by
  have h : ({pt n} : Set K) = {u | ({n} : Set ℕ) ∈ u} := by
    ext u
    constructor
    · rintro rfl
      exact Ultrafilter.mem_pure.mpr rfl
    · intro hu
      obtain ⟨m, hm, he⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_singleton n) hu
      obtain rfl : m = n := hm
      exact he
  rw [h]
  exact ultrafilter_isOpen_basic _

/-- The remainder together with the principal points indexed by S. -/
def piece (S : Set ℕ) : Set K := {x | ∀ n, pt n = x → n ∈ S}

@[simp] theorem pt_piece {n : ℕ} {S : Set ℕ} : pt n ∈ piece S ↔ n ∈ S :=
  ⟨fun h ↦ h n rfl, fun h _ hm ↦ (pt_injective hm).symm ▸ h⟩

theorem piece_closed (S : Set ℕ) : IsClosed (piece S) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬ ∀ n, pt n = x → n ∈ S at hx
  push Not at hx
  obtain ⟨n, rfl, hn⟩ := hx
  exact ⟨_, singleton_subset_iff.mpr (fun h ↦ hn (pt_piece.mp h)), pt_open n, rfl⟩

abbrev Sys := Set (Set ℕ)

/-- Sets meeting J only finitely. -/
def away (J : Set ℕ) : Sys := {S | (S ∩ J).Finite}

/-- The family of compact inverse images under a candidate equalizer. -/
def supports {L : Type*} [TopologicalSpace L] (e : L → K) : Sys :=
  {S | IsCompact (e ⁻¹' piece S)}

/-- The principal points outside the interior of the compact neighbourhood. -/
def exceptions {L : Type*} [TopologicalSpace L] (e : L → K) (N : Set L) : Set ℕ :=
  pt ⁻¹' (e '' (interior N)ᶜ)

variable {L : Type*} [TopologicalSpace L] {e : L → K}

/-- The compact sets in L over a closed subset of K are determined by
the isolated points outside a single compact neighbourhood. -/
theorem compact_preimage_iff (he : Continuous e) (hi : Function.Injective e)
    {N : Set L} (hN : IsCompact N) (hF : e ⁻¹' piece ∅ ⊆ interior N)
    {C : Set K} (hC : IsClosed C) :
    IsCompact (e ⁻¹' C) ↔ ((pt ⁻¹' C) ∩ exceptions e N).Finite := by
  have aux (x : L) (hx : x ∉ interior N) : ∃ n, pt n = e x := by
    by_contra hn
    exact hx (hF (show e x ∈ piece ∅ from fun n ha ↦ (hn ⟨n, ha⟩).elim))
  constructor
  · intro hc
    let D := e '' ((e ⁻¹' C) ∩ (interior N)ᶜ)
    have hd : IsCompact D := (hc.inter_right isOpen_interior.isClosed_compl).image he
    have hdis : IsDiscrete D := by
      apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := aux x hx.2
      refine ⟨{e x}, hn ▸ pt_open n, ?_⟩
      exact inter_eq_left.mpr (singleton_subset_iff.mpr ⟨x, hx, rfl⟩)
    apply ((hd.finite hdis).preimage pt_injective.injOn).subset
    rintro n ⟨hn, x, hx, hxn⟩
    exact ⟨x, ⟨show e x ∈ C from hxn.symm ▸ hn, hx⟩, hxn⟩
  · intro hf
    apply (hN.union (((hf.image pt).preimage hi.injOn).isCompact)).of_isClosed_subset
      (hC.preimage he)
    intro x hx
    by_cases h : x ∈ interior N
    · exact Or.inl (interior_subset h)
    obtain ⟨n, hn⟩ := aux x h
    exact Or.inr ⟨n, ⟨show pt n ∈ C from hn.symm ▸ hx, x, h, hn.symm⟩, hn⟩

theorem supports_eq (he : Continuous e) (hi : Function.Injective e)
    {N : Set L} (hN : IsCompact N) (hF : e ⁻¹' piece ∅ ⊆ interior N) :
    supports e = away (exceptions e N) := by
  ext S
  have h : pt ⁻¹' piece S = S := Set.ext fun _ ↦ pt_piece
  exact (compact_preimage_iff he hi hN hF (piece_closed S)).trans (by rw [h]; rfl)

/-- Every locally compact candidate has one exceptional set. -/
theorem classify [LocallyCompactSpace L] (he : Continuous e) (hi : Function.Injective e)
    (hF : IsCompact (e ⁻¹' piece ∅)) : ∃ J, supports e = away J := by
  obtain ⟨N, hN, hF', -⟩ := exists_compact_between hF isOpen_univ (subset_univ _)
  exact ⟨_, supports_eq he hi hN hF'⟩

/-- Model for the equalizer. Give each exceptional point its own summand. -/
abbrev Split (J : Set ℕ) := ↥(piece Jᶜ) ⊕ ↥J

def proj (J : Set ℕ) : Split J → K :=
  Sum.elim Subtype.val (pt ∘ Subtype.val)

theorem proj_continuous (J : Set ℕ) : Continuous (proj J) :=
  continuous_sum_dom.mpr ⟨continuous_subtypeVal, continuous_of_discreteTopology⟩

private theorem ne_mixed {J : Set ℕ} (x : piece Jᶜ) (y : J) : x.val ≠ pt y.val :=
  fun h ↦ (x.property y.val h.symm) y.property

theorem proj_bijective (J : Set ℕ) : Function.Bijective (proj J) := by
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (ne_mixed x y h).elim
    · exact (ne_mixed y x h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (pt_injective h))
  · intro x
    by_cases h : x ∈ piece Jᶜ
    · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
    change ¬ ∀ n, pt n = x → n ∈ Jᶜ at h
    push Not at h
    obtain ⟨n, hn, h⟩ := h
    exact ⟨Sum.inr ⟨n, by simpa using h⟩, hn⟩

theorem split_locallyCompact (J : Set ℕ) : LocallyCompactSpace (Split J) := by
  have : CompactSpace (piece Jᶜ) := isCompact_iff_compactSpace.mp (piece_closed _).isCompact
  have : WeaklyLocallyCompactSpace (Split J) := by
    constructor
    rintro (x | x)
    · exact ⟨_, isCompact_range continuous_inl, isOpen_range_inl.mem_nhds ⟨x, rfl⟩⟩
    · exact ⟨_, (isCompact_singleton (x := x)).image continuous_inr,
        (isOpenMap_inr _ (isOpen_discrete _)).mem_nhds (mem_image_of_mem _ rfl)⟩
  infer_instance

theorem supports_proj (J : Set ℕ) : supports (proj J) = away J := by
  have : CompactSpace (piece Jᶜ) := isCompact_iff_compactSpace.mp (piece_closed _).isCompact
  let N : Set (Split J) := range Sum.inl
  have hN : IsCompact N := isCompact_range continuous_inl
  have hO : interior N = N := isOpen_range_inl.interior_eq
  have hF : proj J ⁻¹' piece ∅ ⊆ interior N := by
    rw [hO]
    rintro (x | x) h
    · exact ⟨_, rfl⟩
    · exact (pt_piece.mp (show pt x.val ∈ piece ∅ from h)).elim
  have hJ : exceptions (proj J) N = J := by
    ext n
    unfold exceptions
    rw [hO]
    constructor
    · rintro ⟨x | x, hx, h⟩
      · exact (hx ⟨_, rfl⟩).elim
      · exact (pt_injective (show pt x.val = pt n from h)) ▸ x.property
    · exact fun hn ↦ ⟨Sum.inr ⟨n, hn⟩, by simp [N], rfl⟩
  rw [supports_eq (proj_continuous J) (proj_bijective J).1 hN hF, hJ]

/-- A compact Hausdorff cover of K admits a section. -/
theorem split_cover {V : Type*} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    (f : V → K) (hc : Continuous f) (hs : Function.Surjective f) :
    ∃ s : K → V, Continuous s ∧ f ∘ s = id := by
  choose v hv using fun n ↦ hs (pt n)
  have h := continuous_ultrafilter_extend v
  refine ⟨_, h, denseRange_pure.equalizer (hc.comp h) continuous_id ?_⟩
  funext n
  exact (congrArg f (ultrafilter_extend_pure v n)).trans (hv n)

/-- Compact support is equivalent to existence of a continuous lift on
every compact family with the indicated image. -/
theorem lift_iff {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (he : Continuous e) (hb : Function.Bijective e)
    {b : T → K} (hc : Continuous b) :
    (∃ u : T → L, Continuous u ∧ e ∘ u = b) ↔ IsCompact (e ⁻¹' range b) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [range_comp, preimage_image_eq _ hb.1]
    exact isCompact_range hu
  · intro h
    have : CompactSpace (e ⁻¹' range b) := isCompact_iff_compactSpace.mp h
    let r : ↥(e ⁻¹' range b) → K := e ∘ Subtype.val
    have hr : IsEmbedding r :=
      ((he.comp continuous_subtypeVal).isClosedEmbedding
        (hb.1.comp Subtype.val_injective)).isEmbedding
    choose u hu using fun t ↦ hb.2 (b t)
    let v : T → ↥(e ⁻¹' range b) := fun t ↦ ⟨u t, t, (hu t).symm⟩
    have hv : Continuous v := hr.continuous_iff.mpr ((show r ∘ v = b from funext hu).symm ▸ hc)
    exact ⟨_, continuous_subtypeVal.comp hv, funext hu⟩

/-- Ideal on the isolated set. We include the improper ideal. -/
structure SupportIdeal (I : Sys) : Prop where
  fin : ∀ {S : Set ℕ}, S.Finite → S ∈ I
  lower : ∀ {S T : Set ℕ}, S ⊆ T → T ∈ I → S ∈ I
  union : ∀ {S T : Set ℕ}, S ∈ I → T ∈ I → S ∪ T ∈ I

/-- A greatest member modulo finite differences. -/
def HasTop (I : Sys) : Prop :=
  ∃ A ∈ I, ∀ S ∈ I, (S \ A).Finite

/-- The ideal of sets meeting every member of I only finitely. -/
def orth (I : Sys) : Sys := {J | I ⊆ away J}

/-- Realization by a locally profinite bijection to K, with compact
inverse image of the remainder. All examples here are small spaces. -/
def Realized (I : Sys) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : TotallyDisconnectedSpace L)
    (_ : LocallyCompactSpace L) (e : L → K), Continuous e ∧ Function.Bijective e ∧
      IsCompact (e ⁻¹' piece ∅) ∧ supports e = I

/-- An enlargement through which all realized enlargements factor. -/
def LeastExtension (I H : Sys) : Prop :=
  I ⊆ H ∧ Realized H ∧ ∀ G, I ⊆ G → Realized G → H ⊆ G

theorem realized_iff {I : Sys} : Realized I ↔ ∃ J, I = away J := by
  constructor
  · rintro ⟨L, _, _, _, _, e, he, hb, hF, rfl⟩
    exact classify he hb.1 hF
  · rintro ⟨J, rfl⟩
    have := split_locallyCompact J
    refine ⟨Split J, inferInstance, inferInstance, inferInstance, inferInstance, proj J,
      proj_continuous J, proj_bijective J, ?_, supports_proj J⟩
    change ∅ ∈ supports (proj J)
    rw [supports_proj]
    exact finite_empty.inter_of_left _

theorem away_sub_iff {J H : Set ℕ} : away J ⊆ away H ↔ (H \ J).Finite := by
  constructor
  · intro h
    have hj : Jᶜ ∈ away J := by simp [away]
    have hh : (Jᶜ ∩ H).Finite := h hj
    rwa [sdiff_eq, inter_comm]
  · intro h S hS
    apply ((show (S ∩ J).Finite from hS).union h).subset
    intro n hn
    by_cases hj : n ∈ J
    · exact Or.inl ⟨hn.1, hj⟩
    · exact Or.inr ⟨hn.2, hj⟩

/-- First criterion. When is the original support ideal realized? -/
theorem realized_iff_top {I : Sys} (hI : SupportIdeal I) : Realized I ↔ HasTop I := by
  rw [realized_iff]
  constructor
  · rintro ⟨J, rfl⟩
    refine ⟨Jᶜ, by simp [away], fun S h ↦ ?_⟩
    rw [sdiff_compl]
    exact h
  · rintro ⟨A, hA, h⟩
    refine ⟨Aᶜ, Subset.antisymm (fun S hS ↦ h S hS) ?_⟩
    intro S hS
    apply hI.lower _ (hI.union hA (hI.fin (show (S ∩ Aᶜ).Finite from hS)))
    intro n hn
    by_cases h : n ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hn, h⟩

/-- Second criterion. The obstruction to a least realized enlargement is a
failure of the greatest-member condition on the *orthogonal* ideal. -/
theorem least_iff_orth_top {I : Sys} :
    (∃ H, LeastExtension I H) ↔ HasTop (orth I) := by
  constructor
  · rintro ⟨H, hIH, hr, h⟩
    obtain ⟨J, rfl⟩ := realized_iff.mp hr
    exact ⟨J, hIH, fun A hA ↦ away_sub_iff.mp
      (h _ hA (realized_iff.mpr ⟨A, rfl⟩))⟩
  · rintro ⟨J, hJ, h⟩
    refine ⟨_, hJ, realized_iff.mpr ⟨J, rfl⟩, ?_⟩
    intro G hG hr
    obtain ⟨A, rfl⟩ := realized_iff.mp hr
    exact away_sub_iff.mpr (h A hG)

/-- The sets omitted by the free ultrafilter extending the cofinite filter. -/
def omitted : Sys := {S | S ∉ hyperfilter ℕ}

theorem omitted_ideal : SupportIdeal omitted where
  fin h := h.notMem_hyperfilter
  lower h hT hS := hT (mem_of_superset hS h)
  union hS hT h := (Ultrafilter.union_mem_iff.mp h).elim hS hT

/-- Every infinite set contains an infinite omitted subset. -/
theorem omitted_tall {S : Set ℕ} (hS : S.Infinite) :
    ∃ T ∈ omitted, T ⊆ S ∧ T.Infinite := by
  let f := hS.natEmbedding S
  let a (n : ℕ) := (f (2 * n)).val
  let b (n : ℕ) := (f (2 * n + 1)).val
  have ha : Function.Injective a := by
    intro n m h
    have := f.injective (show f (2 * n) = f (2 * m) from Subtype.ext h)
    omega
  have hb : Function.Injective b := by
    intro n m h
    have := f.injective (show f (2 * n + 1) = f (2 * m + 1) from Subtype.ext h)
    omega
  by_cases h : range a ∈ hyperfilter ℕ
  · refine ⟨range b, ?_, range_subset_iff.mpr (fun n ↦ (f _).property),
      infinite_range_of_injective hb⟩
    intro h'
    obtain ⟨_, ⟨n, rfl⟩, m, hm⟩ := Filter.nonempty_of_mem (Filter.inter_mem h h')
    have := f.injective (show f (2 * m + 1) = f (2 * n) from Subtype.ext hm)
    omega
  · exact ⟨range a, h, range_subset_iff.mpr (fun n ↦ (f _).property),
      infinite_range_of_injective ha⟩

/-- Strict separation. The only realized enlargement is the full ideal.
The original ideal itself is proper. -/
theorem strict_separation :
    ¬ Realized omitted ∧ LeastExtension omitted univ := by
  have hall (H : Sys) (hH : omitted ⊆ H) (hr : Realized H) : univ ⊆ H := by
    obtain ⟨J, rfl⟩ := realized_iff.mp hr
    have hJ : J.Finite := by
      by_contra hn
      obtain ⟨S, hS, hs, hi⟩ := omitted_tall hn
      exact hi ((show (S ∩ J).Finite from hH hS).subset (subset_inter Subset.rfl hs))
    exact fun S _ ↦ hJ.inter_of_right S
  constructor
  · intro hr
    have hu : univ ∈ omitted := hall _ Subset.rfl hr (mem_univ _)
    exact hu Filter.univ_mem
  · refine ⟨subset_univ _, realized_iff.mpr ⟨∅, ?_⟩, hall⟩
    ext S
    simp [away]

end
end ScottishSixteen.Support
