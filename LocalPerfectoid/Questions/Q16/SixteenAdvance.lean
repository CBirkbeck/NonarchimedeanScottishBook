module

public import LocalPerfectoid.Questions.Q16.SixteenMain

@[expose] public section
open Set Topology OnePoint
namespace ScottishSixteen

noncomputable section
attribute [local instance] t2_A t2_P separated_A separated_P

/-!
# Problem 16. Intersections of kernels on compact tests

We calculate the intersection of the test relations. It is the union
of the diagonal and the row graphs, taken *locally for finite closed
covers*. It is strictly smaller than the pointwise orbit relation.

We then rule out a least invariant kernel even allowing a locally
profinite presentation only after a profinite surjection. All the tests
in the second statement are profinite. No diamond API is assumed.
-/

section Intersection
variable {T : Type*} [TopologicalSpace T] {b c : T → A}

/-- Equality in the test with thresholds k means a continuous family of arrows. -/
def TestEq (k : ℕ → ℕ) (b c : T → A) : Prop :=
  ∃ u : T → Arrow k, Continuous u ∧ ∀ t, endpoints (u t) = (b t, c t)

/-- The diagonal together with finitely many graphs suffices on one compact test. -/
def FiniteRows (b c : T → A) : Prop :=
  ∃ s : Set ℕ, s.Finite ∧ ∀ t, b t = c t ∨
    ∃ n ∈ s, ∃ p : P, b t = row n p ∧ c t = row n (flipP p)

/-- The active rows of a pair, recording only genuine, nonidentity arrows. -/
def active (b c : T → A) : Set ℕ :=
  {n | ∃ (m : ℕ) (e : Bool) (t : T), b t = atom n m e ∧ c t = atom n m (!e)}

theorem active_finite [CompactSpace T] (h : ∀ k, TestEq k b c) :
    (active b c).Finite := by
  classical
  choose m e t hb hc using fun n : active b c ↦ n.property
  let k := fun n ↦ if hn : n ∈ active b c then m ⟨n, hn⟩ + 1 else 0
  obtain ⟨u, hu, he⟩ := h k
  let g : T → ℕ := fun w ↦ (u w).val.2
  have hg : Continuous g := (continuous_subtypeVal.comp hu).snd
  have hf := isCompact_iff_finite.mp (isCompact_range hg)
  apply Set.Finite.of_finite_image (f := Nat.succ) _ Nat.succ_injective.injOn
  apply hf.subset
  rintro _ ⟨n, hn, rfl⟩
  let i : active b c := ⟨n, hn⟩
  refine ⟨t i, ?_⟩
  have hp : rel k (endpoints (u (t i))).1 (endpoints (u (t i))).2 (g (t i)) :=
    (u (t i)).property
  rw [he, hb, hc] at hp
  have hi : m i < k n := by
    simp only [k, dite_eq_left hn]
    exact Nat.lt_succ_self _
  exact rel_unique hp (Or.inr ⟨(flip_atom _ _ _).symm,
    ((index_atom k n (m i) (e i)).trans (ite_eq_left hi)).symm⟩)

private theorem atom_of_moved {x : A} (h : x ≠ flip x) :
    ∃ n m e, x = atom n m e := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z =>
    obtain ⟨n, p⟩ := z
    induction p using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe y => exact ⟨n, y.1, y.2, rfl⟩

theorem finiteRows_of_tests [CompactSpace T] (h : ∀ k, TestEq k b c) :
    FiniteRows b c := by
  refine ⟨active b c, active_finite h, ?_⟩
  intro t
  by_cases he : b t = c t
  · exact Or.inl he
  obtain ⟨u, -, hu⟩ := h (fun _ ↦ 0)
  have hp : rel (fun _ ↦ 0) (endpoints (u t)).1 (endpoints (u t)).2 (u t).val.2 :=
    (u t).property
  rw [hu] at hp
  have hf : c t = flip (b t) := (hp.resolve_left fun h' ↦ he h'.1.symm).1
  obtain ⟨n, m, e, ha⟩ := atom_of_moved (fun hh ↦ he (hh.trans hf.symm))
  rw [ha, flip_atom] at hf
  exact Or.inr ⟨n, ⟨m, e, t, ha, hf⟩, OnePoint.some (m, e), ha, hf⟩

/-- A lift over the finite union is automatically continuous. Each piece has
compact parameter space, and the endpoints determine the lift uniquely. -/
theorem testEq_of_finite_exceptions (hb : Continuous b) (hc : Continuous c)
    (k : ℕ → ℕ) {s : Set ℕ} (hs : s.Finite)
    (ht : ∀ t, rel k (b t) (c t) 0 ∨
      ∃ n ∈ s, ∃ p : P, b t = row n p ∧ c t = row n (flipP p)) : TestEq k b c := by
  let Z := {p : A × A | rel k p.1 p.2 0}
  have : CompactSpace Z := isCompact_iff_compactSpace.mp (rel_closed k 0).isCompact
  let z : Z → Arrow k := fun p ↦ ⟨(p.val, 0), p.property⟩
  have hz : Continuous z := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  have hex (t : T) : ∃ a : Arrow k, endpoints a = (b t, c t) := by
    rcases ht t with h | ⟨n, -, p, hb', hc'⟩
    · exact ⟨z ⟨(b t, c t), h⟩, rfl⟩
    · exact ⟨rowArrow k n p, Prod.ext hb'.symm hc'.symm⟩
  choose u hu using hex
  refine ⟨u, continuous_iff_isClosed.mpr ?_, hu⟩
  intro F hF
  let D := endpoints '' (z '' (z ⁻¹' F))
  let G := fun n ↦ endpoints '' (rowArrow k n '' ((rowArrow k n) ⁻¹' F))
  have hD : IsClosed D :=
    (((hF.preimage hz).isCompact.image hz).image endpoints_continuous).isClosed
  have hG (n : ℕ) : IsClosed (G n) :=
    (((hF.preimage (rowArrow_continuous n)).isCompact.image
      (rowArrow_continuous n)).image endpoints_continuous).isClosed
  have he : u ⁻¹' F = (fun t ↦ (b t, c t)) ⁻¹' (D ∪ ⋃ n ∈ s, G n) := by
    ext t
    change u t ∈ F ↔ (b t, c t) ∈ D ∪ ⋃ n ∈ s, G n
    constructor
    · intro htF
      rcases ht t with h | ⟨n, hn, p, hb', hc'⟩
      · let p : Z := ⟨(b t, c t), h⟩
        have heq : z p = u t := endpoints_injective (hu t).symm
        exact Or.inl ⟨_, ⟨p, show z p ∈ F by rw [heq]; exact htF, rfl⟩, rfl⟩
      · have heq : rowArrow k n p = u t :=
          endpoints_injective ((Prod.ext hb'.symm hc'.symm).trans (hu t).symm)
        exact Or.inr (mem_biUnion hn ⟨_, ⟨p, show rowArrow k n p ∈ F by
          rw [heq]; exact htF, rfl⟩, Prod.ext hb'.symm hc'.symm⟩)
    · rintro (⟨a, ⟨x, hx, rfl⟩, he⟩ | h)
      · rw [endpoints_injective ((hu t).trans he.symm)]
        exact hx
      · obtain ⟨n, -, a, ⟨p, hp, rfl⟩, he⟩ := mem_iUnion₂.mp h
        rw [endpoints_injective ((hu t).trans he.symm)]
        exact hp
  rw [he]
  exact (hD.union (hs.isClosed_biUnion fun n _ ↦ hG n)).preimage (hb.prodMk hc)

theorem FiniteRows.testEq (hb : Continuous b) (hc : Continuous c)
    (h : FiniteRows b c) (k : ℕ → ℕ) : TestEq k b c := by
  obtain ⟨s, hs, ht⟩ := h
  exact testEq_of_finite_exceptions hb hc k hs
    fun t ↦ (ht t).imp_left fun he ↦ Or.inl ⟨he.symm, rfl⟩

/-- Exact test calculation for continuous maps from any quasicompact space.
No Hausdorff or separation hypothesis on the source is required. -/
theorem tests_iff_finiteRows [CompactSpace T] (hb : Continuous b) (hc : Continuous c) :
    (∀ k, TestEq k b c) ↔ FiniteRows b c :=
  ⟨finiteRows_of_tests, fun h ↦ h.testEq hb hc⟩

/-- The pointwise orbit map does not identify the correct compact families. -/
theorem flip_not_all_tests : ¬∀ k, TestEq k id flip := by
  intro h
  obtain ⟨n, hn⟩ := (active_finite h).exists_notMem
  exact hn ⟨0, false, atom n 0 false, rfl, flip_atom _ _ _⟩

theorem testEq_comp {S : Type*} [TopologicalSpace S] {f : S → T}
    {k : ℕ → ℕ} (h : TestEq k b c) (hf : Continuous f) :
    TestEq k (b ∘ f) (c ∘ f) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨u ∘ f, hu.comp hf, fun t ↦ he (f t)⟩

/-- The test relations descend along quotient maps, in particular profinite covers. -/
theorem testEq_descend {S : Type*} [TopologicalSpace S] {f : S → T}
    {k : ℕ → ℕ} (h : TestEq k (b ∘ f) (c ∘ f)) (hf : IsQuotientMap f) :
    TestEq k b c := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨s, hs⟩ := hf.surjective.hasRightInverse
  have hse (t : T) : endpoints ((u ∘ s) t) = (b t, c t) := by
    simpa only [Function.comp_apply, hs t] using he (s t)
  refine ⟨u ∘ s, hf.continuous_iff.mpr ?_, hse⟩
  have hcomp : (u ∘ s) ∘ f = u :=
    funext fun x ↦ endpoints_injective ((hse (f x)).trans (he x).symm)
  rw [hcomp]
  exact hu

end Intersection

namespace Family

/-- Relations are evaluated on pairs of continuous maps from profinite tests.
In the definitions below values on other inputs are ignored. -/
abbrev Rel := ∀ {T : Type} [TopologicalSpace T], (T → A) → (T → A) → Prop

def Sub (R S : Rel) : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b c : T → A}, Continuous b → Continuous c → R b c → S b c

/-- Conditions on the kernel of an invariant map restricted to A. -/
structure Invariant (R : Rel) : Prop where
  refl : ∀ {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b : T → A}, Continuous b → R b b
  symm : ∀ {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b c : T → A}, Continuous b → Continuous c → R b c → R c b
  trans : ∀ {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b c d : T → A}, Continuous b → Continuous c → Continuous d →
      R b c → R c d → R b d
  rows : ∀ n, R (row n) (row n ∘ flipP)
  pull : ∀ {S T : Type} [TopologicalSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    [CompactSpace S] [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b c : T → A} {f : S → T}, Continuous b → Continuous c →
      Continuous f → R b c → R (b ∘ f) (c ∘ f)
  descend : ∀ {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b c : T → A}, Continuous b → Continuous c →
    ∀ {ι : Type} [Finite ι] (S : ι → Type) [∀ i, TopologicalSpace (S i)] [∀ i, T2Space (S i)]
      [∀ i, TotallyDisconnectedSpace (S i)] [∀ i, CompactSpace (S i)] (f : ∀ i, S i → T),
      (∀ i, Continuous (f i)) → (∀ t, ∃ i x, f i x = t) →
      (∀ i, R (b ∘ f i) (c ∘ f i)) → R b c

/-- Local representability of the kernel on profinite tests after replacing A by V.
The map e realizes L as a subfunctor of the square of V. No subspace
topology on this image is assumed. -/
def Covered (R : Rel) : Prop :=
  ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : TotallyDisconnectedSpace V)
    (_ : CompactSpace V) (f : V → A), Continuous f ∧ Function.Surjective f ∧
  ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : TotallyDisconnectedSpace L)
    (_ : LocallyCompactSpace L) (e : L → V × V), Continuous e ∧ Function.Injective e ∧
  ∀ {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] (b c : T → V), Continuous b → Continuous c →
    (R (f ∘ b) (f ∘ c) ↔ ∃ u : T → L, Continuous u ∧ ∀ t, e (u t) = (b t, c t))

def test (k : ℕ → ℕ) : Rel := fun b c ↦ TestEq k b c

theorem test_invariant (k : ℕ → ℕ) : Invariant (test k) where
  refl hb := ⟨_, identity_continuous.comp hb, fun _ ↦ rfl⟩
  symm _ _ h := by
    obtain ⟨u, hu, he⟩ := h
    exact ⟨reverseArrow ∘ u, reverse_continuous.comp hu, fun t ↦ congrArg Prod.swap (he t)⟩
  trans := by
    intro T _ _ _ _ b c d _ _ _ h g
    obtain ⟨u, hu, he⟩ := h
    obtain ⟨v, hv, hf⟩ := g
    let w : T → Pair k := fun t ↦ ⟨(u t, v t), by
      change (endpoints (u t)).2 = (endpoints (v t)).1
      rw [he, hf]⟩
    have hw : Continuous w := (hu.prodMk hv).subtype_mk _
    exact ⟨composeArrow ∘ w, compose_continuous.comp hw,
      fun t ↦ by change ((endpoints (u t)).1, (endpoints (v t)).2) = (b t, d t); rw [he, hf]⟩
  rows n := ⟨rowArrow k n, rowArrow_continuous n, fun _ ↦ rfl⟩
  pull _ _ hf h := testEq_comp h hf
  descend := by
    intro T _ _ _ _ b c _ _ ι _ S _ _ _ _ f hf hs h
    let g : (Σ i, S i) → T := fun y ↦ f y.1 y.2
    have hg : Continuous g := continuous_sigma hf
    have sur : Function.Surjective g := by
      intro t
      obtain ⟨i, x, hx⟩ := hs t
      exact ⟨⟨i, x⟩, hx⟩
    apply testEq_descend _ (hg.isClosedMap.isQuotientMap hg sur)
    change ∀ i, TestEq k (b ∘ f i) (c ∘ f i) at h
    unfold TestEq at h
    choose u hu he using h
    exact ⟨fun y ↦ u y.1 y.2, continuous_sigma hu, fun y ↦ he y.1 y.2⟩

theorem test_covered (k : ℕ → ℕ) : Covered (test k) := by
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, id, continuous_id,
    Function.surjective_id, Arrow k, inferInstance, inferInstance, disconnected_arrow k,
    locallyCompact_arrow k, endpoints, endpoints_continuous, endpoints_injective,
    fun _ _ _ _ ↦ Iff.rfl⟩

/-- The image of a single compact family contains the diagonal and both
orientations of a tail of each row. The tail may depend on the row. -/
theorem compact_family {R : Rel} (hR : Invariant R) (hp : Covered R) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : TotallyDisconnectedSpace T)
      (_ : CompactSpace T) (b c : T → A),
      Continuous b ∧ Continuous c ∧ R b c ∧ (∀ a, ∃ t, b t = a ∧ c t = a) ∧
      ∀ n, ∃ k, ∀ m ≥ k, ∀ a, ∃ t, b t = atom n m a ∧ c t = atom n m (!a) := by
  obtain ⟨V, topV, tV, tdV, cV, f, hf, hs, L, topL, tL, tdL, lcL, e, he, hi, h⟩ := hp
  have := diagonal_compact f hf
  obtain ⟨d, hd, ed⟩ := (h (T := Diagonal f) (fun x ↦ x.val.1) (fun x ↦ x.val.2)
    continuous_subtypeVal.fst continuous_subtypeVal.snd).mp (by
      have heq : (f ∘ fun x : Diagonal f ↦ x.val.2) =
          (f ∘ fun x : Diagonal f ↦ x.val.1) := funext fun x ↦ x.property.symm
      rw [heq]
      exact hR.refl (hf.comp continuous_subtypeVal.fst))
  obtain ⟨N, hN, hdN, -⟩ := exists_compact_between
    (isCompact_range hd) isOpen_univ (subset_univ _)
  have := isCompact_iff_compactSpace.mp hN
  let b : N → V := fun x ↦ (e x.val).1
  let c : N → V := fun x ↦ (e x.val).2
  have hb : Continuous b := he.fst.comp continuous_subtypeVal
  have hc : Continuous c := he.snd.comp continuous_subtypeVal
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, f ∘ b, f ∘ c,
    hf.comp hb, hf.comp hc, (h b c hb hc).mpr ⟨Subtype.val, continuous_subtypeVal, fun _ ↦ rfl⟩, ?_,
    ?_⟩
  · intro a
    obtain ⟨v, hv⟩ := hs a
    let z : Diagonal f := ⟨(v, v), rfl⟩
    refine ⟨⟨d z, interior_subset (hdN (mem_range_self _))⟩, ?_, ?_⟩
    · change f (e (d z)).1 = _
      rw [ed]
      exact hv
    · change f (e (d z)).2 = _
      rw [ed]
      exact hv
  intro n
  have := rowPairs_compact f hf n
  obtain ⟨r, hr, er⟩ := (h (T := RowPairs f n) (fun x ↦ x.val.1.1) (fun x ↦ x.val.1.2)
    continuous_subtypeVal.fst.fst continuous_subtypeVal.fst.snd).mp (by
      have heq : (f ∘ fun x : RowPairs f n ↦ x.val.1.1) =
          row n ∘ fun x : RowPairs f n ↦ x.val.2 := funext fun x ↦ x.property.1
      have heq' : (f ∘ fun x : RowPairs f n ↦ x.val.1.2) =
          (row n ∘ flipP) ∘ fun x : RowPairs f n ↦ x.val.2 := funext fun x ↦ x.property.2
      rw [heq, heq']
      exact hR.pull (row_continuous n) ((row_continuous n).comp flipP.continuous)
        continuous_subtypeVal.snd (hR.rows n))
  have hfix (x : RowPairs f n) (hx : x.val.2 = ∞) : r x ∈ interior N := by
    have eq : f x.val.1.1 = f x.val.1.2 := by
      rw [x.property.1, x.property.2, hx, flipP_infty]
    exact hdN ⟨⟨x.val.1, eq⟩, hi ((ed _).trans (er x).symm)⟩
  let C : Set P := (fun x : RowPairs f n ↦ x.val.2) '' (r ⁻¹' (interior N)ᶜ)
  have hC : IsClosed C :=
    (((isOpen_interior.isClosed_compl.preimage hr).isCompact).image
      continuous_subtypeVal.snd).isClosed
  have ho : (∞ : P) ∈ Cᶜ := by
    rintro ⟨x, hx, heq⟩
    exact hx (hfix x heq)
  have hfin := isCompact_iff_finite.mp
    (((OnePoint.isOpen_iff_of_mem ho).mp hC.isOpen_compl).2)
  obtain ⟨k, hk⟩ := (hfin.image Prod.fst).bddAbove
  refine ⟨k + 1, ?_⟩
  intro m hm a
  obtain ⟨x, hx⟩ := rowPairs_surjective f hs n (OnePoint.some (m, a))
  have hn : r x ∈ N := by
    apply interior_subset
    by_contra hh
    exact Nat.not_le_of_lt hm (hk ⟨(m, a), fun h' ↦ h' ⟨x, hh, hx⟩, rfl⟩)
  refine ⟨⟨r x, hn⟩, ?_, ?_⟩
  · change f (e (r x)).1 = _
    rw [er]
    exact x.property.1.trans (congrArg (row n) hx)
  · change f (e (r x)).2 = _
    rw [er]
    exact x.property.2.trans (congrArg (row n ∘ flipP) hx)

/-- A test relation excludes each candidate, on a profinite test. -/
theorem not_below_all_tests {R : Rel} (hR : Invariant R) (hp : Covered R) :
    ∃ k, ¬ Sub R (test k) := by
  obtain ⟨T, top, t2, td, cp, b, c, hb, hc, hr, -, ha⟩ := compact_family hR hp
  by_contra! h
  obtain ⟨n, hn⟩ := (active_finite fun k ↦ h k hb hc hr).exists_notMem
  obtain ⟨m, hm⟩ := ha n
  exact hn ⟨m, false, hm m le_rfl false⟩

/-- A nonempty family of invariant equivalence relations satisfying descent
and admitting presentations after covers has no least member. -/
theorem no_least :
    (∃ R : Rel, Invariant R ∧ Covered R) ∧
    ¬∃ R : Rel, Invariant R ∧ Covered R ∧ ∀ S : Rel, Invariant S → Covered S → Sub R S := by
  refine ⟨⟨_, test_invariant (fun _ ↦ 0), test_covered _⟩, ?_⟩
  rintro ⟨R, hR, hp, h⟩
  obtain ⟨k, hk⟩ := not_below_all_tests hR hp
  exact hk (h _ (test_invariant k) (test_covered k))

/-- Descent along the closed incidence spaces of a compact family
and finitely many row graphs. -/
private theorem family_descent {R : Rel} (hR : Invariant R)
    {B : Type} [TopologicalSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [CompactSpace B] {p q : B → A} (hp : Continuous p) (hq : Continuous q)
    (hr : R p q) (x₀ : B)
    {T : Type} [TopologicalSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    [CompactSpace T] {b c : T → A} (hb : Continuous b) (hc : Continuous c)
    {s : Set ℕ} (hs : s.Finite)
    (ht : ∀ t, (∃ x, b t = p x ∧ c t = q x) ∨
      ∃ n ∈ s, ∃ a : P, b t = row n a ∧ c t = row n (flipP a)) : R b c := by
  have := hs.to_subtype
  let E : Option s → Set (T × B × P)
    | none => {x | b x.1 = p x.2.1 ∧ c x.1 = q x.2.1}
    | Option.some n => {x | b x.1 = row n x.2.2 ∧ c x.1 = row n (flipP x.2.2)}
  have hE (i : Option s) : IsClosed (E i) := by
    cases i with
    | none =>
      exact (isClosed_eq (hb.comp continuous_fst) (hp.comp continuous_snd.fst)).inter
        (isClosed_eq (hc.comp continuous_fst) (hq.comp continuous_snd.fst))
    | some n =>
      exact (isClosed_eq (hb.comp continuous_fst)
        ((row_continuous n).comp continuous_snd.snd)).inter
        (isClosed_eq (hc.comp continuous_fst)
        (((row_continuous n).comp flipP.continuous).comp continuous_snd.snd))
  have compactE : ∀ i : Option s, CompactSpace (E i) :=
    fun i ↦ isCompact_iff_compactSpace.mp (hE i).isCompact
  let f := fun i (x : E i) ↦ x.val.1
  refine hR.descend hb hc (fun i ↦ E i) f (fun i ↦ continuous_subtypeVal.fst) ?_ ?_
  · intro t
    rcases ht t with ⟨x, hb', hc'⟩ | ⟨n, hn, a, hb', hc'⟩
    · exact ⟨none, ⟨(t, x, ∞), hb', hc'⟩, rfl⟩
    · exact ⟨Option.some ⟨n, hn⟩, ⟨(t, x₀, a), hb', hc'⟩, rfl⟩
  · rintro (_ | n)
    · let g := fun x : E none ↦ x.val.2.1
      have eb : b ∘ f none = p ∘ g := funext fun x ↦ x.property.1
      have ec : c ∘ f none = q ∘ g := funext fun x ↦ x.property.2
      rw [eb, ec]
      have := compactE none
      exact hR.pull hp hq continuous_subtypeVal.snd.fst hr
    · let g := fun x : E (Option.some n) ↦ x.val.2.2
      have eb : b ∘ f (Option.some n) = row n ∘ g := funext fun x ↦ x.property.1
      have ec : c ∘ f (Option.some n) = (row n ∘ flipP) ∘ g := funext fun x ↦ x.property.2
      rw [eb, ec]
      have := compactE (Option.some n)
      exact hR.pull (row_continuous n) ((row_continuous n).comp flipP.continuous)
        continuous_subtypeVal.snd.snd (hR.rows n)

/-- The test kernels are coinitial among all invariant relations
admitting a presentation after a cover. -/
theorem tests_coinitial {R : Rel} (hR : Invariant R) (hp : Covered R) :
    ∃ k, Sub (test k) R := by
  obtain ⟨B, top, t2, td, cp, p, q, hp', hq, hr, hd, ht⟩ := compact_family hR hp
  choose k hk using ht
  obtain ⟨x₀, -⟩ := hd ∞
  refine ⟨k, ?_⟩
  intro T _ _ _ _ b c hb hc h
  obtain ⟨u, hu, he⟩ := h
  let g := fun t : T ↦ (u t).val.2
  have hg : Continuous g := (continuous_subtypeVal.comp hu).snd
  have hf := isCompact_iff_finite.mp (isCompact_range hg)
  apply family_descent hR hp' hq hr x₀ hb hc (hf.preimage Nat.succ_injective.injOn)
  intro t
  have hy : rel k (endpoints (u t)).1 (endpoints (u t)).2 (g t) := (u t).property
  rw [he] at hy
  by_cases eq : b t = c t
  · obtain ⟨x, hx, hy'⟩ := hd (c t)
    exact Or.inl ⟨x, eq.trans hx.symm, hy'.symm⟩
  have hflip : c t = flip (b t) := (hy.resolve_left fun h' ↦ eq h'.1.symm).1
  have hi : g t = index k (b t) := (hy.resolve_left fun h' ↦ eq h'.1.symm).2
  obtain ⟨n, m, a, ha⟩ := atom_of_moved (fun hh ↦ eq (hh.trans hflip.symm))
  rw [ha, flip_atom] at hflip
  by_cases hm : m < k n
  · exact Or.inr ⟨n, ⟨t, hi.trans ((congrArg (index k) ha).trans
      ((index_atom k n m a).trans (ite_eq_left hm)))⟩, OnePoint.some (m, a), ha, hflip⟩
  · obtain ⟨x, hx, hy'⟩ := hk n m (Nat.le_of_not_lt hm) a
    exact Or.inl ⟨x, ha.trans hx.symm, hflip.trans hy'.symm⟩

/-- Every invariant relation satisfying descent identifies all pairs
supported on finitely many rows. -/
theorem finiteRows_sub {R : Rel} (hR : Invariant R) : Sub FiniteRows R := by
  intro T _ _ _ _ b c hb hc h
  obtain ⟨s, hs, ht⟩ := h
  exact family_descent hR continuous_id continuous_id (hR.refl continuous_id) ∞ hb hc hs
    fun t ↦ (ht t).imp_left fun he ↦ ⟨c t, he, rfl⟩

theorem finiteRows_invariant : Invariant FiniteRows := by
    constructor
    · intro T _ _ _ _ b hb
      exact ⟨∅, finite_empty, fun t ↦ Or.inl rfl⟩
    · intro T _ _ _ _ b c hb hc h
      exact finiteRows_of_tests fun k ↦ (test_invariant k).symm hb hc (h.testEq hb hc k)
    · intro T _ _ _ _ b c d hb hc hd h g
      exact finiteRows_of_tests fun k ↦
        (test_invariant k).trans hb hc hd (h.testEq hb hc k) (g.testEq hc hd k)
    · exact fun n ↦ finiteRows_of_tests fun k ↦ (test_invariant k).rows n
    · intro S T _ _ _ _ _ _ _ _ b c f hb hc hf h
      exact finiteRows_of_tests fun k ↦
        (test_invariant k).pull hb hc hf (h.testEq hb hc k)
    · intro T _ _ _ _ b c hb hc ι _ S _ _ _ _ f hf hs h
      exact finiteRows_of_tests fun k ↦ (test_invariant k).descend hb hc S f hf hs
        fun i ↦ (h i).testEq (hb.comp (hf i)) (hc.comp (hf i)) k

/-- The orbit kernel, computed on profinite tests, cannot acquire a
locally profinite presentation after *any* profinite cover. -/
theorem finiteRows_not_covered : ¬ Covered FiniteRows := by
  intro hp
  obtain ⟨k, hk⟩ := not_below_all_tests finiteRows_invariant hp
  exact hk fun hb hc h ↦ h.testEq hb hc k

/-- Inclusion of test kernels is exactly eventual domination in reverse order. -/
theorem test_sub_iff {s k : ℕ → ℕ} :
    Sub (test s) (test k) ↔ {n | s n < k n}.Finite := by
  constructor
  · intro h
    let Z := {x : A | index s x = 0}
    have : CompactSpace Z := isCompact_iff_compactSpace.mp (index_closed s 0).isCompact
    have hh : TestEq s (Subtype.val : Z → A) (flip ∘ Subtype.val) := by
      refine ⟨fun z ↦ ⟨((z.val, flip z.val), 0), Or.inr ⟨rfl, z.property.symm⟩⟩, ?_, fun _ ↦ rfl⟩
      exact ((continuous_subtypeVal.prodMk (flip.continuous.comp continuous_subtypeVal)).prodMk
        continuous_const).subtype_mk _
    obtain ⟨u, hu, he⟩ := h continuous_subtypeVal (flip.continuous.comp continuous_subtypeVal) hh
    let g := fun z : Z ↦ (u z).val.2
    have hg : Continuous g := (continuous_subtypeVal.comp hu).snd
    have hf := isCompact_iff_finite.mp (isCompact_range hg)
    apply Set.Finite.of_finite_image (f := Nat.succ) _ Nat.succ_injective.injOn
    apply hf.subset
    rintro _ ⟨n, hn, rfl⟩
    let z : Z := ⟨atom n (s n) false, by simp [Z]⟩
    refine ⟨z, ?_⟩
    have hp : rel k (endpoints (u z)).1 (endpoints (u z)).2 (g z) := (u z).property
    rw [he] at hp
    exact rel_unique hp (Or.inr ⟨rfl, ((index_atom k n (s n) false).trans
      (ite_eq_left (show s n < k n from hn))).symm⟩)
  · intro h T _ _ _ _ b c hb hc he
    obtain ⟨u, hu, he⟩ := he
    let g := fun t : T ↦ (u t).val.2
    have hg : Continuous g := (continuous_subtypeVal.comp hu).snd
    have hf := isCompact_iff_finite.mp (isCompact_range hg)
    apply testEq_of_finite_exceptions hb hc k (h.union (hf.preimage Nat.succ_injective.injOn))
    intro t
    have hp : rel s (endpoints (u t)).1 (endpoints (u t)).2 (g t) := (u t).property
    rw [he] at hp
    rcases hp with ⟨he', -⟩ | ⟨he', hi⟩
    · exact Or.inl (Or.inl ⟨he', rfl⟩)
    by_cases h0 : index k (b t) = 0
    · exact Or.inl (Or.inr ⟨he', h0.symm⟩)
    obtain ⟨n, m, e, ha, hm, -⟩ := index_atom_of_ne_zero k h0
    refine Or.inr ⟨n, ?_, OnePoint.some (m, e), ha, he'.trans (congrArg flip ha)⟩
    by_cases hs : s n < k n
    · exact Or.inl hs
    exact Or.inr ⟨t, hi.trans ((congrArg (index s) ha).trans
      ((index_atom s n m e).trans (ite_eq_left (lt_of_lt_of_le hm (Nat.le_of_not_lt hs)))))⟩

/-- No countable subfamily of the test diamonds can give the obstruction. -/
theorem countable_lower_bound (K : ℕ → ℕ → ℕ) :
    ∃ k, ∀ i, Sub (test k) (test (K i)) := by
  choose k hk using fun n : ℕ ↦ ((finite_Iic n).image fun i ↦ K i n).bddAbove
  refine ⟨k, fun i ↦ test_sub_iff.mpr ((finite_Iio i).subset ?_)⟩
  intro n hn
  change n < i
  exact lt_of_not_ge fun h ↦ (not_lt_of_ge (hk n ⟨i, h, rfl⟩)) hn

/-- Every countable family of candidate kernels has a common covered
lower bound. The failure of a least member is genuinely uncountable. -/
theorem countable_refinement (R : ℕ → Rel) (hR : ∀ i, Invariant (R i))
    (hp : ∀ i, Covered (R i)) : ∃ k, ∀ i, Sub (test k) (R i) := by
  choose K hK using fun i ↦ tests_coinitial (hR i) (hp i)
  obtain ⟨k, hk⟩ := countable_lower_bound K
  refine ⟨k, ?_⟩
  intro i T _ _ _ _ b c hb hc hr
  exact hK i hb hc (hk i hb hc hr)

/-- The threshold order computes actual continuous comparison morphisms,
including at all points of the compact component. -/
theorem comparison_iff {s k : ℕ → ℕ} :
    (∃ g : Arrow s → Arrow k, Continuous g ∧ ∀ x, endpoints (g x) = endpoints x) ↔
    Sub (test s) (test k) := by
  constructor
  · rintro ⟨g, hg, he⟩ T _ _ _ _ b c _ _ ⟨u, hu, he'⟩
    exact ⟨g ∘ u, hg.comp hu, fun t ↦ (he _).trans (he' t)⟩
  · intro h
    let Z := fun i ↦ {p : A × A | rel s p.1 p.2 i}
    have hex (i : ℕ) : ∃ g : Z i → Arrow k, Continuous g ∧ ∀ z, endpoints (g z) = z.val := by
      have : CompactSpace (Z i) := isCompact_iff_compactSpace.mp (rel_closed s i).isCompact
      apply h (T := Z i) continuous_subtypeVal.fst continuous_subtypeVal.snd
      exact ⟨fun z ↦ ⟨(z.val, i), z.property⟩, (continuous_subtypeVal.prodMk
        continuous_const).subtype_mk _, fun _ ↦ rfl⟩
    choose g hg he using hex
    let G : Arrow s → Arrow k := fun x ↦ g x.val.2 ⟨x.val.1, x.property⟩
    refine ⟨G, continuous_iff_continuousAt.mpr ?_, fun x ↦ he _ _⟩
    intro x
    let i := x.val.2
    let S := {y : Arrow s | y.val.2 = i}
    have ho : IsOpen S := (isOpen_discrete ({i} : Set ℕ)).preimage continuous_subtypeVal.snd
    apply ContinuousOn.continuousAt _ (ho.mem_nhds (show x ∈ S from rfl))
    apply continuousOn_iff_continuous_domRestrict.mpr
    let p : S → Z i := fun y ↦ ⟨endpoints y.val, by
      rw [← show y.val.val.2 = i from y.property]
      exact y.val.property⟩
    have hp : Continuous p := (endpoints_continuous.comp continuous_subtypeVal).subtype_mk _
    have hG : S.domRestrict G = g i ∘ p := by
      funext y
      exact endpoints_injective ((he _ _).trans (he i (p y)).symm)
    rw [hG]
    exact (hg i).comp hp

/-- Even permitting arbitrary covered kernels as lower bounds, a family of
tests has a lower bound exactly when it is eventually bounded. -/
theorem common_bound_iff {ι : Type*} (K : ι → ℕ → ℕ) :
    (∃ R : Rel, Invariant R ∧ Covered R ∧ ∀ i, Sub R (test (K i))) ↔
      ∃ k : ℕ → ℕ, ∀ i, {n | k n < K i n}.Finite := by
  constructor
  · rintro ⟨R, hR, hp, h⟩
    obtain ⟨k, hk⟩ := tests_coinitial hR hp
    refine ⟨k, fun i ↦ test_sub_iff.mp ?_⟩
    intro T _ _ _ _ b c hb hc hr
    exact h i hb hc (hk hb hc hr)
  · rintro ⟨k, hk⟩
    exact ⟨_, test_invariant k, test_covered k, fun i ↦ test_sub_iff.mpr (hk i)⟩

end Family
end
end ScottishSixteen
