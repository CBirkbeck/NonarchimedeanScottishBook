module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.LocalizationTopology.Trivial
public import TauCeti.RingTheory.Huber.OpenIdeal
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.LaurentCover.Restrict
import TauCeti.RingTheory.Valuation.ValuativeRel.BigOperators

/-! # Rational covers by successive Laurent cuts

We adapt the refinement products in Tau Ceti's
`Spa.RationalSubset.Refinement` to a cover of a single rational domain.
Inserting an extra unit in each slot provides a uniform lower bound for a
maximum product. This also works for incomplete Tate rings. Comparing one
element at a time gives a finite tree whose branches are formal refinements
of the original presentation. The current winner divides the denominator,
so each comparison is a Laurent cut on the completed parent. -/

@[expose] public section
noncomputable section

namespace ScottishNine.LaurentTree
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open scoped Classical Pointwise
variable {A : Type*} [CommRing A] [TopologicalSpace A] {P : PairOfDefinition A}
  (Aplus : Subring A)

abbrev Admissible (p : P.Presentation) := IsOpen (Ideal.span (p.num : Set A) : Set A)

def domain (p : P.Presentation) : Set (spa Aplus) :=
  Subtype.val ⁻¹' rationalSubset Aplus p.num p.den

theorem domain_common (p q : P.Presentation) :
    domain Aplus (p.commonRefinement q) = domain Aplus p ∩ domain Aplus q := by
  simp only [domain, Presentation.commonRefinement_num, Presentation.commonRefinement_den,
    ← rationalSubset_inter, Set.preimage_inter]

theorem domain_trivial (P : PairOfDefinition A) :
    domain Aplus (Presentation.trivial P) = Set.univ := by
  ext x
  simp only [domain, Presentation.trivial_num, Presentation.trivial_den,
    rationalSubset_singleton_one, Set.mem_preimage, Set.mem_univ, iff_true]
  exact x.property

theorem admissible_trivial (P : PairOfDefinition A) : Admissible (Presentation.trivial P) := by
  simp [Admissible]

variable [IsTopologicalRing A]

theorem admissible_common {p q : P.Presentation} (hp : Admissible p) (hq : Admissible q) :
    Admissible (p.commonRefinement q) := by
  unfold Admissible
  rw [Presentation.commonRefinement_num]
  exact P.isOpen_span_insert_mul_insert hp hq

omit [IsTopologicalRing A] in
theorem open_pair (c : Aˣ) (a : A) :
    IsOpen (Ideal.span (({a, (c : A)} : Finset A) : Set A) : Set A) := by
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show (c : A) ∈
    (({a, (c : A)} : Finset A) : Set A) by simp)) c.isUnit]
  exact isOpen_univ

/-- A cut by `a/b` on a presentation where `|c| ≤ |b|`.
The unit `c` guarantees admissibility of the new presentation over the base. -/
def branch (p : P.Presentation) (c : Aˣ) (a b : A) : P.Presentation :=
  p.commonRefinement ⟨{a, (c : A)}, b, P.hasDenominatorPower_of_isOpen_span _ _ _ (open_pair c a)⟩

def overlap (p : P.Presentation) (c : Aˣ) (a b : A) :=
  (branch p c a b).commonRefinement (branch p c b a)

theorem admissible_branch {p : P.Presentation} (hp : Admissible p) (c : Aˣ) (a b : A) :
    Admissible (branch p c a b) := admissible_common hp (open_pair c a)

theorem admissible_overlap {p : P.Presentation} (hp : Admissible p) (c : Aˣ) (a b : A) :
    Admissible (overlap p c a b) :=
  admissible_common (admissible_branch hp c a b) (admissible_branch hp c b a)

theorem le_branch (p : P.Presentation) (c : Aˣ) (a b : A) :
    p ≤ branch p c a b := Presentation.le_commonRefinement_left ..

theorem dvd_branch (p : P.Presentation) (c : Aˣ) (a b : A) :
    b ∣ (branch p c a b).den := by
  rw [branch, Presentation.commonRefinement_den]
  exact dvd_mul_left _ _

theorem dvd_overlap (p : P.Presentation) (c : Aˣ) (a b : A) :
    b ∣ (overlap p c a b).den := by
  rw [overlap, Presentation.commonRefinement_den]
  exact dvd_mul_of_dvd_left (dvd_branch ..) _

def Lower (p : P.Presentation) (c : Aˣ) (b : A) :=
  ∀ x ∈ domain Aplus p, x.val.valuation c ≤ x.val.valuation b

theorem mem_branch (p : P.Presentation) (c : Aˣ) (a b : A) (x : spa Aplus) :
    x ∈ domain Aplus (branch p c a b) ↔
      x ∈ domain Aplus p ∧ x.val.valuation a ≤ x.val.valuation b ∧
        x.val.valuation c ≤ x.val.valuation b := by
  rw [branch, domain_common, Set.mem_inter_iff]
  change _ ∧ x.val ∈ rationalSubset Aplus {a, (c : A)} b ↔ _
  rw [mem_rationalSubset_iff]
  simp only [x.property, true_and, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    ← valuation_le_iff, map_zero]
  exact and_congr_right fun _ ↦ ⟨And.left, fun h ↦ ⟨h, not_le_of_gt
    ((pos_iff_ne_zero.mpr (c.isUnit.map x.val.valuation).ne_zero).trans_le h.2)⟩⟩

/-- The adic loci on both sides and on the overlap are precisely the
weak comparisons and the equality locus, including higher ranks. -/
theorem domains {p : P.Presentation} {c : Aˣ} {b : A} (h : Lower Aplus p c b) (a : A) :
    domain Aplus (branch p c a b) =
      {x ∈ domain Aplus p | x.val.valuation a ≤ x.val.valuation b} ∧
    domain Aplus (branch p c b a) =
      {x ∈ domain Aplus p | x.val.valuation b ≤ x.val.valuation a} ∧
    domain Aplus (overlap p c a b) =
      {x ∈ domain Aplus p | x.val.valuation a = x.val.valuation b} := by
  have l : domain Aplus (branch p c a b) =
      {x ∈ domain Aplus p | x.val.valuation a ≤ x.val.valuation b} := by
    ext x
    rw [mem_branch]
    exact and_congr_right fun hx ↦ ⟨And.left, fun he ↦ ⟨he, h x hx⟩⟩
  have r : domain Aplus (branch p c b a) =
      {x ∈ domain Aplus p | x.val.valuation b ≤ x.val.valuation a} := by
    ext x
    rw [mem_branch]
    exact and_congr_right fun hx ↦ ⟨And.left, fun he ↦ ⟨he, (h x hx).trans he⟩⟩
  refine ⟨l, r, ?_⟩
  rw [overlap, domain_common, l, r]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_antisymm_iff]
  tauto

section Refinement

variable {ι : Type*} (V : ι → Set (spa Aplus))

/-- An explicit finite proof tree. A node records both Laurent halves
and their overlap. Its divisor condition makes the current ratio a section
already on the algebraic localization. -/
inductive Refines : P.Presentation → Prop
  | leaf (p : P.Presentation) (i : ι) (h : domain Aplus p ⊆ V i) : Refines p
  | cut (p : P.Presentation) (c : Aˣ) (a b : A)
      (hb : b ∣ p.den) (h : Lower Aplus p c b)
      (left : Refines (branch p c a b)) (right : Refines (branch p c b a))
      (both : Refines (overlap p c a b)) : Refines p

/-- A finite family can be compared by keeping a current maximum.
A fixed small unit starts the comparison and stays below every subsequent
maximum. Ties may go to either half, so the overlap has its own subtree. -/
theorem tree_of_max [Nonempty ι] {p : P.Presentation} (S : Finset A) (c : Aˣ)
    (hdom : ∀ x ∈ domain Aplus p, ∃ a ∈ S, x.val.valuation c < x.val.valuation a)
    (href : ∀ b ∈ S, ∃ i, ∀ x ∈ domain Aplus p,
      (∀ a ∈ S, x.val.valuation a ≤ x.val.valuation b) → x ∈ V i) :
    Refines Aplus V p := by
  suffices aux : ∀ T : Finset A, T ⊆ S → ∀ q : P.Presentation,
      domain Aplus q ⊆ domain Aplus p → ∀ b ∈ insert (c : A) S,
      b ∣ q.den → Lower Aplus q c b →
      (∀ x ∈ domain Aplus q, ∀ a ∈ S, a ∉ T → x.val.valuation a ≤ x.val.valuation b) →
      Refines Aplus V q from
    aux S (Finset.Subset.refl S) p (Set.Subset.refl _) c (Finset.mem_insert_self ..)
      c.isUnit.dvd (fun _ _ ↦ le_rfl) (fun _ _ _ ha hn ↦ absurd ha hn)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ q hq b hb _ _ hmax
    rcases Finset.mem_insert.mp hb with rfl | hb
    · obtain ⟨i⟩ := ‹Nonempty ι›
      apply Refines.leaf _ i
      intro x hx
      obtain ⟨a, ha, hlt⟩ := hdom x (hq hx)
      exact absurd (hmax x hx a ha (by simp)) hlt.not_ge
    obtain ⟨i, hi⟩ := href b hb
    exact .leaf _ i (fun x hx ↦ hi x (hq hx) fun a ha ↦ hmax x hx a ha (by simp))
  | @insert a T _ ih =>
    intro hS q hq b hb hd hlow hmax
    obtain ⟨ha, hT⟩ := Finset.insert_subset_iff.mp hS
    obtain ⟨hl, hr, ho⟩ := domains Aplus hlow a
    have next (u : P.Presentation) (hu : domain Aplus u ⊆ domain Aplus q)
        (d : A) (hd' : d ∈ insert (c : A) S) (hdv : d ∣ u.den)
        (hu' : ∀ x ∈ domain Aplus u, x.val.valuation a ≤ x.val.valuation d ∧
          x.val.valuation b ≤ x.val.valuation d) : Refines Aplus V u := by
      refine ih hT u (hu.trans hq) d hd' hdv
        (fun x hx ↦ (hlow x (hu hx)).trans (hu' x hx).2) ?_
      intro x hx y hy hyT
      rcases eq_or_ne y a with rfl | ne
      · exact (hu' x hx).1
      exact (hmax x (hu hx) y hy (by simp [ne, hyT])).trans (hu' x hx).2
    refine .cut q c a b hd hlow ?_ ?_ ?_
    · refine next _ (by rw [hl]; exact fun _ h ↦ h.1) b hb (dvd_branch ..) ?_
      rw [hl]
      exact fun _ h ↦ ⟨h.2, le_rfl⟩
    · refine next _ (by rw [hr]; exact fun _ h ↦ h.1) a
        (Finset.mem_insert_of_mem ha) (dvd_branch ..) ?_
      rw [hr]
      exact fun _ h ↦ ⟨le_rfl, h.2⟩
    refine next _ (by rw [ho]; exact fun _ h ↦ h.1) b hb (dvd_overlap ..) ?_
    rw [ho]
    exact fun _ h ↦ ⟨h.2.le, le_rfl⟩

end Refinement

section Products

variable {κ : Type*} [Fintype κ] (T : κ → Finset A) (s : κ → A) (c : κ → Aˣ)

/-- Local version of Huber's refinement products. Besides a numerator or
the denominator, each slot can take a fixed small unit. At least one slot
must take its denominator. -/
private def products : Finset A :=
  {σ ∈ Fintype.piFinset (fun i ↦ insert (c i : A) (insert (s i) (T i))) |
    ∃ i, σ i = s i}.image fun σ ↦ ∏ i, σ i

omit [TopologicalSpace A] [IsTopologicalRing A] in
private theorem mem_products {b : A} :
    b ∈ products T s c ↔ ∃ σ : κ → A,
      (∀ i, σ i ∈ insert (c i : A) (insert (s i) (T i))) ∧
      (∃ i, σ i = s i) ∧ ∏ i, σ i = b := by
  simp [products, and_assoc]

variable {W : Set (spa Aplus)}
  (hc : ∀ i, ∀ x : spa Aplus, ∃ t ∈ T i, x.val.valuation (c i) < x.val.valuation t)
  (hw : ∀ x ∈ W, ∃ i, x.val ∈ rationalSubset Aplus (T i) (s i))

omit [IsTopologicalRing A] in
include hc hw in
private theorem products_dominate (x : spa Aplus) (hx : x ∈ W) :
    ∃ a ∈ products T s c, x.val.valuation (∏ i, c i : Aˣ) < x.val.valuation a := by
  obtain ⟨i, hi⟩ := hw x hx
  obtain ⟨t, ht, hlt⟩ := hc i x
  have hls := hlt.trans_le ((valuation_le_iff _ _ _).mpr
    (((mem_rationalSubset_iff ..).mp hi).2.1 t ht))
  let f : κ → A := fun j ↦ (c j : A)
  refine ⟨_, (mem_products T s c).mpr ⟨Function.update f i (s i), ?_, ⟨i, by simp⟩, rfl⟩, ?_⟩
  · intro j
    rcases eq_or_ne j i with rfl | h <;> simp [*, f]
  rw [Units.coe_prod]
  change x.val.valuation (∏ j, f j) < _
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), map_mul, map_mul]
  apply mul_lt_mul_of_pos_right hls
  unfold f
  rw [← Units.coe_prod]
  exact pos_iff_ne_zero.mpr ((Units.isUnit _).map x.val.valuation).ne_zero

omit [IsTopologicalRing A] in
include hc hw in
/-- If a product maximizes the values, its distinguished denominator
identifies a member of the original cover. Switching to a second
distinguished slot lets the first one vary without losing admissibility. -/
private theorem products_refine {b : A} (hb : b ∈ products T s c) :
    ∃ i, ∀ x ∈ W, (∀ a ∈ products T s c, x.val.valuation a ≤ x.val.valuation b) →
      x.val ∈ rationalSubset Aplus (T i) (s i) := by
  obtain ⟨σ, hσ, ⟨k, hk⟩, rfl⟩ := (mem_products ..).mp hb
  refine ⟨k, fun x hx h ↦ ?_⟩
  let _ := x.val.toValuativeRel
  have hmax (a : A) (ha : a ∈ products T s c) : a ≤ᵥ ∏ i, σ i :=
    (valuation_le_iff ..).mp (h a ha)
  have h0 : 0 <ᵥ ∏ i, σ i := by
    obtain ⟨a, ha, hl⟩ := products_dominate Aplus T s c hc hw x hx
    rw [← valuation_lt_iff, map_zero]
    exact (lt_of_le_of_lt zero_le hl).trans_le (h a ha)
  obtain ⟨l, hl⟩ := hw x hx
  rcases eq_or_ne l k with rfl | hlk
  · exact hl
  have hls : σ l ≤ᵥ s l := by
    have hle := ((mem_rationalSubset_iff ..).mp hl).2.1
    rcases Finset.mem_insert.mp (hσ l) with h | h
    · obtain ⟨t, ht, hlt⟩ := hc l x
      rw [h]
      exact ((valuation_le_iff ..).mp hlt.le).trans (hle t ht)
    exact (Finset.mem_insert.mp h).elim (fun h ↦ h ▸ .rfl) (hle _)
  have hprod := TauCeti.ValuativeRel.prod_vle_prod_update (s := Finset.univ) hls
  refine (mem_rationalSubset_iff ..).mpr ⟨x.property, fun a ha ↦ ?_,
    hk ▸ TauCeti.ValuativeRel.zero_vlt_prod_iff.mp h0 k (Finset.mem_univ k)⟩
  have hmem : ∏ i, Function.update (Function.update σ l (s l)) k a i ∈ products T s c :=
    (mem_products ..).mpr ⟨_, fun i ↦ by grind, ⟨l, by simp [hlk]⟩, rfl⟩
  simpa [hk, hlk.symm] using (TauCeti.ValuativeRel.prod_update_vle_prod_iff (fun i hi _ ↦
    TauCeti.ValuativeRel.zero_vlt_prod_iff.mp (h0.trans_vle hprod) i hi)
    (Finset.mem_univ k)).mp ((hmax _ hmem).trans hprod)

end Products

section Descent

variable {ι : Type*} (V : ι → Set (spa Aplus))

/-- Every open cover of a rational domain of a Tate ring admits a finite
tree of binary Laurent cuts on the original presentations. There is no
completeness or separatedness hypothesis. -/
theorem tree [IsTateRing A] [Nonempty ι] {p : P.Presentation} (hp : Admissible p)
    (hv : ∀ i, IsOpen (V i)) (hcov : domain Aplus p ⊆ ⋃ i, V i) :
    Refines Aplus V p := by
  have hp' : domain Aplus p ∈ spaRationalFamily Aplus :=
    mem_spaRationalFamily_iff.mpr ⟨_, _, hp, rfl⟩
  obtain ⟨W, hW, hwf, href, hcov'⟩ := exists_finite_spaRationalFamily_refinement hp' V hv hcov
  let := hwf.fintype
  choose T s hT he using fun i : W ↦ mem_spaRationalFamily_iff.mp (hW i.property)
  choose c hc using fun i : W ↦
    exists_unit_forall_mem_spa_exists_vlt Aplus (T := T i) (IsTateRing.eq_top_of_isOpen (hT i))
  have hl (i : W) (x : spa Aplus) : ∃ t ∈ T i, x.val.valuation (c i) < x.val.valuation t := by
    obtain ⟨t, ht, hlt⟩ := hc i x.val x.property
    exact ⟨t, ht, (valuation_lt_iff ..).mpr hlt⟩
  have hw (x : spa Aplus) (hx : x ∈ domain Aplus p) :
      ∃ i, x.val ∈ rationalSubset Aplus (T i) (s i) := by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov' hx)
    refine ⟨⟨U, hU⟩, ?_⟩
    change x ∈ (Subtype.val ⁻¹' rationalSubset Aplus (T ⟨U, hU⟩) (s ⟨U, hU⟩) : Set (spa Aplus))
    rw [← he]
    exact hxU
  refine tree_of_max Aplus V (products T s c) (∏ i, c i)
    (products_dominate Aplus T s c hl hw) ?_
  intro b hb
  obtain ⟨i, hi⟩ := products_refine Aplus T s c hl hw hb
  obtain ⟨j, hj⟩ := href _ i.property
  rw [he i] at hj
  exact ⟨j, fun x hx h ↦ hj (hi x hx h)⟩

/-- The sole analytic descent hypothesis needed by the tree. The
denominator divides the current denominator and hence is a unit on the
algebraic localization. -/
def Cuts (C : P.Presentation → Prop) :=
  ∀ (p : P.Presentation) (c : Aˣ) (a b : A), Admissible p → b ∣ p.den →
    Lower Aplus p c b → C (branch p c a b) → C (branch p c b a) →
    C (overlap p c a b) → C p

theorem Refines.descend {p : P.Presentation} (ht : Refines Aplus V p)
    (C : P.Presentation → Prop) (hcut : Cuts Aplus C) (hp : Admissible p)
    (hloc : ∀ q : P.Presentation, p ≤ q → Admissible q →
      ∀ i, domain Aplus q ⊆ V i → C q) : C p := by
  induction ht with
  | leaf p i h => exact hloc p le_rfl hp i h
  | cut p c a b hb h _ _ _ il ir io =>
    apply hcut p c a b hp hb h
    · exact il (admissible_branch hp ..) fun q hq ↦ hloc q ((le_branch ..).trans hq)
    · exact ir (admissible_branch hp ..) fun q hq ↦ hloc q ((le_branch ..).trans hq)
    exact io (admissible_overlap hp ..) fun q hq ↦ hloc q
      ((le_branch p c a b).trans ((Presentation.le_commonRefinement_left ..).trans hq))

theorem descent [IsTateRing A] [Nonempty ι] {p : P.Presentation}
    (hp : Admissible p) (hv : ∀ i, IsOpen (V i)) (hcov : domain Aplus p ⊆ ⋃ i, V i)
    (C : P.Presentation → Prop) (hcut : Cuts Aplus C)
    (hloc : ∀ q : P.Presentation, p ≤ q → Admissible q →
      ∀ i, domain Aplus q ⊆ V i → C q) : C p :=
  Refines.descend Aplus V (tree Aplus V hp hv hcov) C hcut hp hloc

theorem global [IsTateRing A] [Nonempty ι] (hv : ∀ i, IsOpen (V i))
    (hcov : ⋃ i, V i = Set.univ) (C : P.Presentation → Prop) (hcut : Cuts Aplus C)
    (hloc : ∀ q : P.Presentation, Admissible q → ∀ i, domain Aplus q ⊆ V i → C q) :
    C (Presentation.trivial P) :=
  descent Aplus V (admissible_trivial P) hv (by rw [hcov]; exact Set.subset_univ _) C hcut
    (fun q _ ↦ hloc q)

end Descent

section Pullback

abbrev opens (p : P.Presentation) := spaBasicOpen Aplus p.num p.den

omit [IsTopologicalRing A] in
theorem mem_opens (x : spa Aplus) (p : P.Presentation) :
    x ∈ opens Aplus p ↔ x ∈ domain Aplus p := mem_spaBasicOpen

theorem opens_branch {p : P.Presentation} {c : Aˣ} {b : A} (h : Lower Aplus p c b) (a : A) :
    opens Aplus (branch p c a b) = opens Aplus p ⊓ spaBasicOpen Aplus {a, b} b ∧
    opens Aplus (branch p c b a) = opens Aplus p ⊓ spaBasicOpen Aplus {b} a := by
  obtain ⟨hl, hr, _⟩ := domains Aplus h a
  have hpos (x : spa Aplus) (hx : x ∈ domain Aplus p) : 0 < x.val.valuation b :=
    (pos_iff_ne_zero.mpr (c.isUnit.map x.val.valuation).ne_zero).trans_le (h x hx)
  constructor
  · ext x
    simp only [SetLike.mem_coe]
    rw [mem_opens, hl, TopologicalSpace.Opens.mem_inf, mem_opens, mem_spaBasicOpen,
      mem_rationalSubset_iff]
    simp only [Set.mem_ofPred_eq, x.property, true_and, Finset.forall_mem_insert,
      Finset.mem_singleton,
      forall_eq, ← valuation_le_iff, map_zero, le_refl, and_true]
    exact and_congr_right fun hx ↦ ⟨fun he ↦ ⟨he, (hpos x hx).not_ge⟩, And.left⟩
  ext x
  simp only [SetLike.mem_coe]
  rw [mem_opens, hr, TopologicalSpace.Opens.mem_inf, mem_opens, mem_spaBasicOpen,
    mem_rationalSubset_iff]
  simp only [Set.mem_ofPred_eq, x.property, true_and, Finset.mem_singleton,
    forall_eq, ← valuation_le_iff, map_zero]
  exact and_congr_right fun hx ↦ ⟨fun he ↦ ⟨he, ((hpos x hx).trans_le he).not_ge⟩, And.left⟩

/-- After passing to the actual completed rational localization of the
parent, the three children are precisely Tau Ceti's Laurent opens of one
element and their intersection. -/
theorem laurent {p : P.Presentation} {c : Aˣ} {b : A} (hb : b ∣ p.den)
    (h : Lower Aplus p c b) (a : A) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let pull := locOpensComap P Aplus p.num p.den _ p.hasDenominatorPower
    let D := completedPlusSubring P Aplus p.num p.den _ p.hasDenominatorPower
    let ρ := toCompletionLoc P p.num p.den _ p.hasDenominatorPower
    let u := (isUnit_toCompletionLoc_of_dvd P p.num p.den _ p.hasDenominatorPower hb).unit
    let z := ↑u⁻¹ * ρ a
    pull (opens Aplus (branch p c a b)) = laurentCoverOpen D z true ∧
    pull (opens Aplus (branch p c b a)) = laurentCoverOpen D z false ∧
    pull (opens Aplus (overlap p c a b)) =
      laurentCoverOpen D z true ⊓ laurentCoverOpen D z false := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  intro pull D ρ u z
  obtain ⟨hl, hr⟩ := opens_branch Aplus h a
  have hl' : pull (opens Aplus (branch p c a b)) = laurentCoverOpen D z true := by
    unfold pull z
    rw [hl, locOpensComap_inf, locOpensComap_spaBasicOpen_self, top_inf_eq,
      locOpensComap_spaBasicOpen, laurentCoverOpen_inv_mul_true, Finset.image_insert,
      Finset.image_singleton]
    rfl
  have hr' : pull (opens Aplus (branch p c b a)) = laurentCoverOpen D z false := by
    unfold pull z
    rw [hr, locOpensComap_inf, locOpensComap_spaBasicOpen_self, top_inf_eq,
      locOpensComap_spaBasicOpen, laurentCoverOpen_inv_mul_false, Finset.image_singleton]
    rfl
  refine ⟨hl', hr', ?_⟩
  rw [← hl', ← hr']
  unfold pull opens overlap
  rw [spaBasicOpen_commonRefinement, locOpensComap_inf]

end Pullback

section Local

variable [IsTateRing A]

/-- A predicate can be checked on formal refinements of the given
presentations. Transport is needed only backwards along a formal
refinement leaving the adic domain unchanged. -/
theorem descent_of_refinements {ι : Type*} [Nonempty ι] {p : P.Presentation}
    (hp : Admissible p) (U : ι → P.Presentation) (hu : ∀ i, Admissible (U i))
    (hcov : domain Aplus p ⊆ ⋃ i, domain Aplus (U i))
    (C : P.Presentation → Prop) (hcut : Cuts Aplus C)
    (htransport : ∀ q r : P.Presentation, Admissible q → Admissible r → q ≤ r →
      domain Aplus r = domain Aplus q → C r → C q)
    (hloc : ∀ r : P.Presentation, p ≤ r → Admissible r → ∀ i, U i ≤ r → C r) : C p := by
  refine descent Aplus (fun i ↦ domain Aplus (U i)) hp
    (fun _ ↦ isOpen_val_preimage_rationalSubset ..) hcov C hcut ?_
  intro q hpq hq i hi
  have hr := admissible_common hq (hu i)
  have hl := q.le_commonRefinement_left (U i)
  exact htransport _ _ hq hr hl ((domain_common ..).trans (Set.inter_eq_left.mpr hi))
    (hloc _ (hpq.trans hl) hr i (q.le_commonRefinement_right _))

/-- Version for pointwise rational neighbourhoods. -/
theorem of_neighbourhoods [Nonempty (spa Aplus)] (C : P.Presentation → Prop)
    (hcut : Cuts Aplus C)
    (hloc : ∀ x : spa Aplus, ∃ p : P.Presentation, x ∈ domain Aplus p ∧
      ∀ q : P.Presentation, Admissible q → domain Aplus q ⊆ domain Aplus p → C q) :
    C (Presentation.trivial P) := by
  choose U hu hl using hloc
  exact global Aplus (fun i ↦ domain Aplus (U i))
    (fun _ ↦ isOpen_val_preimage_rationalSubset ..)
    (Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hu x⟩) C hcut
    (fun q hq i hi ↦ hl i q hq hi)

/-- A form for predicates stated entirely in terms of containment of
images of adic spectra, as in the graph-equation application. -/
theorem of_pointwise [Nonempty (spa Aplus)] (Q : Set (spa Aplus) → Prop)
    (hcut : ∀ (W : Set (spa Aplus)) (c : Aˣ) (a b : A),
      (∀ x ∈ W, x.val.valuation c ≤ x.val.valuation b) →
      Q {x ∈ W | x.val.valuation a ≤ x.val.valuation b} →
      Q {x ∈ W | x.val.valuation b ≤ x.val.valuation a} →
      Q {x ∈ W | x.val.valuation a = x.val.valuation b} → Q W)
    (hloc : ∀ x : spa Aplus, ∃ V : Set (spa Aplus), IsOpen V ∧ x ∈ V ∧
      ∀ W ⊆ V, Q W) : Q Set.univ := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  choose V ho hx hv using hloc
  have hc : Cuts Aplus (fun p : P.Presentation ↦ Q (domain Aplus p)) := by
    intro p c a b _ _ h l r o
    obtain ⟨hl, hr, hb⟩ := domains Aplus h a
    rw [hl] at l
    rw [hr] at r
    rw [hb] at o
    exact hcut _ c a b h l r o
  have he := global Aplus V ho (Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hx x⟩)
    (fun p ↦ Q (domain Aplus p)) hc (fun q _ i hi ↦ hv i _ hi)
  rwa [domain_trivial] at he

end Local

end ScottishNine.LaurentTree
end
