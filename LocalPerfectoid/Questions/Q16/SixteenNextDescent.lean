module

public import LocalPerfectoid.Questions.Q16.SixteenNext
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Topology Filter

namespace ScottishSixteen.Descent

/-!
# Problem 16. Descent of locally profinite equalizers

Suppose a subobject of a profinite K pulls back, after replacing K by a
compact cover V, to a locally compact L continuously injected into V.
Its descent datum transports points of L along pairs in V over K.

In ordinary topology the map from L to its quotient by equality in K
is proper. The quotient is Hausdorff,
locally compact and totally disconnected. Neither compactness of L nor
openness of the covering map V → K is required.
-/

variable {K V L : Type*} [TopologicalSpace K] [TopologicalSpace V] [TopologicalSpace L]
  [T2Space K] [CompactSpace V] {f : V → K} {e : L → V}

/-- The pullback of the cover to L. -/
abbrev Pairs (f : V → K) (e : L → V) := {p : L × V // f (e p.1) = f p.2}

/-- The quotient through which the composite to K factors injectively. -/
abbrev Base (f : V → K) (e : L → V) := Quotient (Setoid.ker (f ∘ e))

def toBase (f : V → K) (e : L → V) : L → Base f e := Quotient.mk (Setoid.ker (f ∘ e))

def toK (f : V → K) (e : L → V) : Base f e → K :=
  Quotient.lift (f ∘ e) (fun _ _ h ↦ h)

omit [TopologicalSpace K] [TopologicalSpace V] [TopologicalSpace L]
  [T2Space K] [CompactSpace V] in
theorem toK_injective : Function.Injective (toK f e) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact fun h ↦ Quotient.sound h

omit [T2Space K] [CompactSpace V] in
theorem toK_continuous (hf : Continuous f) (he : Continuous e) :
    Continuous (toK f e) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (hf.comp he)

omit [TopologicalSpace K] [TopologicalSpace V] [TopologicalSpace L]
  [T2Space K] [CompactSpace V] in
theorem eq_base {x y : L} :
    toBase f e x = toBase f e y ↔ f (e x) = f (e y) :=
  ⟨fun h ↦ congrArg (toK f e) h, fun h ↦ Quotient.sound h⟩

/-- Closedness of the quotient uses compactness of V and continuity
of the descent datum. Its fibers are themselves compact. -/
theorem proper (hf : Continuous f) (he : Continuous e) (hi : Function.Injective e)
    (t : Pairs f e → L) (ht : Continuous t) (htr : ∀ p, e (t p) = p.val.2) :
    IsProperMap (toBase f e) := by
  have hq : IsQuotientMap (toBase f e) := isQuotientMap_quotient_mk'
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, ?_, ?_⟩
  · intro S hS
    apply hq.isClosed_preimage.mp
    have hp : IsClosed {p : L × V | f (e p.1) = f p.2} :=
      isClosed_eq ((hf.comp he).comp continuous_fst) (hf.comp continuous_snd)
    have heq : toBase f e ⁻¹' (toBase f e '' S) =
        Prod.fst '' (Subtype.val '' (t ⁻¹' S)) := by
      ext x
      constructor
      · rintro ⟨y, hy, h⟩
        let p : Pairs f e := ⟨(x, e y), eq_base.mp h.symm⟩
        have ht' : t p = y := hi (htr p)
        exact ⟨_, ⟨p, show t p ∈ S from ht'.symm ▸ hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨_, hp, eq_base.mpr ((congrArg f (htr p)).trans p.property.symm)⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ (hp.isClosedMap_subtypeVal _ (hS.preimage ht))
  · intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    let F := {v : V | f (e x) = f v}
    have : CompactSpace F := isCompact_iff_compactSpace.mp
      (isClosed_eq continuous_const hf).isCompact
    let s : F → Pairs f e := fun v ↦ ⟨(x, v.val), v.property⟩
    have hs : Continuous s := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    have heq : toBase f e ⁻¹' {toBase f e x} = range (t ∘ s) := by
      ext z
      constructor
      · intro h
        let v : F := ⟨e z, (eq_base.mp (show toBase f e z = toBase f e x from h)).symm⟩
        exact ⟨v, hi (htr (s v))⟩
      · rintro ⟨v, rfl⟩
        exact eq_base.mpr ((congrArg f (htr (s v))).trans v.property.symm)
    rw [heq]
    exact isCompact_range (ht.comp hs)

/-- A proper surjection from a locally compact space onto a Hausdorff
space makes the latter locally compact. -/
theorem compact_descent {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [LocallyCompactSpace L] {q : L → Z} (hp : IsProperMap q)
    (hs : Function.Surjective q) : LocallyCompactSpace Z := by
  have : WeaklyLocallyCompactSpace Z := by
    constructor
    intro z
    obtain ⟨N, hN, hsub, -⟩ := exists_compact_between
      (hp.isCompact_preimage (isCompact_singleton (x := z))) isOpen_univ (subset_univ _)
    have hopen := (hp.isClosedMap (interior N)ᶜ isOpen_interior.isClosed_compl).isOpen_compl
    have hz : z ∈ (q '' (interior N)ᶜ)ᶜ := by
      rintro ⟨x, hx, h⟩
      exact hx (hsub h)
    refine ⟨_, hN.image hp.continuous, mem_of_superset (hopen.mem_nhds hz) ?_⟩
    intro w hw
    obtain ⟨x, rfl⟩ := hs w
    exact ⟨x, interior_subset (by_contra fun h ↦ hw ⟨x, h, rfl⟩), rfl⟩
  infer_instance

/-- Topological conclusion for descent of the equalizer. -/
theorem locally_profinite [TotallyDisconnectedSpace K] [LocallyCompactSpace L]
    (hf : Continuous f) (he : Continuous e) (hi : Function.Injective e)
    (t : Pairs f e → L) (ht : Continuous t) (htr : ∀ p, e (t p) = p.val.2) :
    T2Space (Base f e) ∧ TotallyDisconnectedSpace (Base f e) ∧
      LocallyCompactSpace (Base f e) := by
  have hc := toK_continuous hf he
  have ht2 := T2Space.of_injective_continuous toK_injective hc
  exact ⟨ht2, ⟨isTotallyDisconnected_of_image hc.continuousOn toK_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩,
    compact_descent (proper hf he hi t ht htr) isQuotientMap_quotient_mk'.surjective⟩

end ScottishSixteen.Descent

namespace ScottishSixteen.Support

/-- For ideals exhausted by an increasing sequence, every set outside
the ideal contains an infinite set orthogonal to the ideal. -/
theorem diagonal {I : Sys} (hI : SupportIdeal I) {A : ℕ → Set ℕ} (hA : Monotone A)
    (ha : ∀ n, A n ∈ I) (hco : ∀ S ∈ I, ∃ n, S ⊆ A n)
    {T : Set ℕ} (hT : T ∉ I) : ∃ J ∈ orth I, J ⊆ T ∧ J.Infinite := by
  have hinf (n : ℕ) : (T \ A n).Infinite := by
    intro h
    apply hT
    apply hI.lower _ (hI.union (ha n) (hI.fin h))
    intro x hx
    by_cases hg : x ∈ A n
    · exact Or.inl hg
    · exact Or.inr ⟨hx, hg⟩
  choose a ha' hgt using fun n ↦ (hinf n).exists_gt n
  refine ⟨range a, ?_, range_subset_iff.mpr (fun n ↦ (ha' n).1), ?_⟩
  · intro S hS
    obtain ⟨m, hm⟩ := hco S hS
    apply ((finite_Iio m).image a).subset
    rintro _ ⟨hx, n, rfl⟩
    exact ⟨n, lt_of_not_ge fun h ↦ (ha' n).2 (hA h (hm hx)), rfl⟩
  · intro h
    obtain ⟨m, hm⟩ := h.bddAbove
    exact (hgt m).not_ge (hm (mem_range_self m))

/-- In the countably generated case the two greatest-member tests agree. -/
theorem countable_criteria {I : Sys} (hI : SupportIdeal I) {A : ℕ → Set ℕ} (hA : Monotone A)
    (ha : ∀ n, A n ∈ I) (hco : ∀ S ∈ I, ∃ n, S ⊆ A n) :
    HasTop (orth I) ↔ HasTop I := by
  constructor
  · rintro ⟨J, hJ, h⟩
    refine ⟨Jᶜ, ?_, fun S hS ↦ ?_⟩
    · by_contra hn
      obtain ⟨B, hB, hsub, hinf⟩ := diagonal hI hA ha hco hn
      exact hinf ((h B hB).subset fun n hn ↦ ⟨hn, hsub hn⟩)
    · rw [sdiff_compl]
      exact (show I ⊆ away J from hJ) hS
  · intro h
    exact least_iff_orth_top.mp
      ⟨I, Subset.rfl, (realized_iff_top hI).mpr h, fun _ hsub _ ↦ hsub⟩

end ScottishSixteen.Support

namespace ScottishSixteen.Descent

/-- The geometric criterion in the general gluing theorem. The family B
can be the invariant clopens of M. We use only relative closedness and the
possibility of thickening compact subsets of U to clopens whose traces
belong to B. For a finite action this follows by taking all translates. -/
theorem boundary_iff {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {M U : Set K} (hm : IsOpen M) {B : Set (Set K)}
    (hb : ∀ S ∈ B, S ⊆ M ∧ closure S ∩ M ⊆ S)
    (ht : ∀ C : Set K, IsCompact C → C ⊆ U →
      ∃ D, IsClopen D ∧ C ⊆ D ∧ D ⊆ U ∧ D ∩ M ∈ B) :
    IsCompact ((Mᶜ ∩ U) ∩ closure M) ↔
      ∃ A ∈ B, closure A ⊆ U ∧ ∀ S ∈ B, closure S ⊆ U → IsCompact (S \ A) := by
  constructor
  · intro hz
    obtain ⟨D, hd, hdz, hdu, hb'⟩ := ht _ hz (fun _ h ↦ h.1.2)
    refine ⟨_, hb', (closure_minimal inter_subset_left hd.isClosed).trans hdu, ?_⟩
    intro S hS hu
    have eq : S \ (D ∩ M) = closure S \ D := by
      ext x
      constructor
      · intro h
        exact ⟨subset_closure h.1, fun hx ↦ h.2 ⟨hx, (hb S hS).1 h.1⟩⟩
      · intro h
        have hx : x ∈ M := by
          by_contra hn
          exact h.2 (hdz ⟨⟨hn, hu h.1⟩, closure_mono (hb S hS).1 h.1⟩)
        exact ⟨(hb S hS).2 ⟨h.1, hx⟩, fun h' ↦ h.2 h'.1⟩
    rw [eq]
    exact (isClosed_closure.sdiff hd.isOpen).isCompact
  · rintro ⟨A, ha, hau, h⟩
    have eq : (Mᶜ ∩ U) ∩ closure M = Mᶜ ∩ closure A := by
      ext x
      constructor
      · rintro ⟨⟨hn, hx⟩, hc⟩
        obtain ⟨D, hd, hxD, hdu, hb'⟩ := ht _ isCompact_singleton (singleton_subset_iff.mpr hx)
        have hxc : x ∈ closure (D ∩ M) :=
          hd.isOpen.inter_closure ⟨hxD rfl, hc⟩
        have hk := h _ hb' ((closure_minimal inter_subset_left hd.isClosed).trans hdu)
        have hsub : D ∩ M ⊆ (D ∩ M) \ A ∪ closure A := by
          intro y hy
          by_cases hya : y ∈ A
          · exact Or.inr (subset_closure hya)
          · exact Or.inl ⟨hy, hya⟩
        exact ⟨hn, (closure_minimal hsub (hk.isClosed.union isClosed_closure)
          hxc).resolve_left fun hh ↦ hn hh.1.2⟩
      · exact fun hx ↦ ⟨⟨hx.1, hau hx.2⟩, closure_mono (hb A ha).1 hx.2⟩
    rw [eq]
    exact (hm.isClosed_compl.inter isClosed_closure).isCompact

end ScottishSixteen.Descent
