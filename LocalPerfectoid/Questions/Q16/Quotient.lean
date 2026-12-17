module

public import LocalPerfectoid.Questions.Q16.SixteenNext
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Two different quotient questions for a gluing along a support ideal

The ambient category may be a category of sheaves. D is a full class of
targets. The only geometric inputs are the effective gluing, the existence
of test objects in D and the description of equalizers on compact probes.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support
open CategoryTheory Set

universe u v
variable {C : Type u} [Category.{v} C] {B : C} {T : Set ℕ → C}
    (c : ∀ S, T S ⟶ B)

/-- The support of two arrows, recorded on the specified probes. -/
def agreement {Y : C} (a b : B ⟶ Y) : Sys := {S | c S ≫ a = c S ≫ b}

/-- A union of probes, with effective gluing of two copies of B along it.
The bicartesian square records both gluing and its kernel relation. -/
structure Sheets (I : Sys) where
  E : C
  Q : C
  e : E ⟶ B
  left : B ⟶ Q
  right : B ⟶ Q
  po : IsPushout e e left right
  pb : IsPullback e e left right
  test : ∀ S, (∃ l : T S ⟶ E, l ≫ e = c S) ↔ S ∈ I
  cover : ∀ {Y : C} (f g : E ⟶ Y), (∀ S ∈ I, ∀ l : T S ⟶ E, l ≫ e = c S →
    l ≫ f = l ≫ g) → f = g

variable {c} {I : Sys} (X : Sheets c I)

theorem Sheets.kernel : agreement c X.left X.right = I := by
  ext S
  change (c S ≫ X.left = c S ≫ X.right) ↔ _
  rw [← X.test S]
  constructor
  · intro h
    exact ⟨_, X.pb.lift_fst _ _ h⟩
  · rintro ⟨l, h⟩
    rw [← h, Category.assoc, Category.assoc, X.po.w]

theorem Sheets.extend {Y : C} (a b : B ⟶ Y) (h : I ⊆ agreement c a b) :
    ∃! f : X.Q ⟶ Y, X.left ≫ f = a ∧ X.right ≫ f = b := by
  have he : X.e ≫ a = X.e ≫ b := by
    apply X.cover
    intro S hS l hl
    rw [← Category.assoc, ← Category.assoc, hl]
    exact h hS
  refine ⟨X.po.desc a b he, ⟨X.po.inl_desc .., X.po.inr_desc ..⟩, ?_⟩
  rintro g ⟨hl, hr⟩
  exact X.po.hom_ext (hl.trans (X.po.inl_desc ..).symm) (hr.trans (X.po.inr_desc ..).symm)

theorem agreement_post {Y Z : C} (a b : B ⟶ Y) (g : Y ⟶ Z) :
    agreement c a b ⊆ agreement c (a ≫ g) (b ≫ g) := by
  intro S hs
  change c S ≫ a = c S ≫ b at hs
  change c S ≫ a ≫ g = c S ≫ b ≫ g
  rw [← Category.assoc, ← Category.assoc, hs]

theorem Sheets.post {Y : C} (f : X.Q ⟶ Y) :
    I ⊆ agreement c (X.left ≫ f) (X.right ≫ f) :=
  X.kernel.ge.trans (agreement_post (c := c) X.left X.right f)

/-- A representable equalizer over the Stone space, tested on the closed
pieces. No equality of support ideals is assumed. -/
def LocalEqualizer (c : ∀ S, T S ⟶ B) {Y : C} (a b : B ⟶ Y) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (_ : LocallyCompactSpace L) (e : L → K),
    Continuous e ∧ Function.Bijective e ∧
    ∀ S, c S ≫ a = c S ≫ b ↔
      ∃ l : ↥(piece S) → L, Continuous l ∧ e ∘ l = Subtype.val

theorem LocalEqualizer.realized {Y : C} {a b : B ⟶ Y} (h : LocalEqualizer c a b)
    (h₀ : ∅ ∈ agreement c a b) : Realized (agreement c a b) := by
  obtain ⟨L, _, _, e, he, hb, hl⟩ := h
  have eq : agreement c a b = supports e := by
    ext S
    have : CompactSpace (piece S) := isCompact_iff_compactSpace.mp (piece_closed S).isCompact
    rw [show S ∈ agreement c a b ↔ _ from hl S, lift_iff he hb continuous_subtypeVal,
      Subtype.range_coe]
    rfl
  rw [eq] at h₀ ⊢
  exact realized_iff.mpr (classify he hb.1 h₀)

/-- Existence of a universal arrow from the ambient quotient to the full
subcategory of D-objects. -/
def Reflects (D : C → Prop) (U : C) : Prop :=
  ∃ (Q : C) (_ : D Q) (q : U ⟶ Q), ∀ (Y : C), D Y →
    ∀ f : U ⟶ Y, ∃! g : Q ⟶ Y, q ≫ g = f

variable {D : C → Prop}

/-- The two inputs needed specifically for the class of targets D. -/
structure Tests (c : ∀ S, T S ⟶ B) (D : C → Prop) : Prop where
  geometric : ∀ {Y : C}, D Y → ∀ a b : B ⟶ Y, (∀ S : Set ℕ, S.Finite → c S ≫ a = c S ≫ b) →
    LocalEqualizer c a b
  models : ∀ J : Set ℕ, ∃ Z : Sheets c (away J), D Z.Q

variable (hI : SupportIdeal I) (d : Tests c D)

include hI d in
theorem Sheets.realized_post {Y : C} (hY : D Y) (f : X.Q ⟶ Y) :
    Realized (agreement c (X.left ≫ f) (X.right ≫ f)) :=
  (d.geometric hY _ _ (fun _ h ↦ X.post f (hI.fin h))).realized (X.post f (hI.fin finite_empty))

include hI d in
theorem Sheets.reflects_iff : Reflects D X.Q ↔ HasTop (orth I) := by
  rw [← least_iff_orth_top]
  constructor
  · rintro ⟨Q, hQ, q, hq⟩
    refine ⟨_, X.post q, X.realized_post hI d hQ q, ?_⟩
    intro H hH hr
    obtain ⟨J, rfl⟩ := realized_iff.mp hr
    obtain ⟨Z, hZ⟩ := d.models J
    obtain ⟨f, ⟨hl, hr⟩, _⟩ := X.extend Z.left Z.right (by rw [Z.kernel]; exact hH)
    obtain ⟨g, hg, _⟩ := hq _ hZ f
    have he := agreement_post (c := c) (X.left ≫ q) (X.right ≫ q) g
    rw [Category.assoc, Category.assoc, hg, hl, hr, Z.kernel] at he
    exact he
  · rintro ⟨H, hH, hr, hmin⟩
    obtain ⟨J, rfl⟩ := realized_iff.mp hr
    obtain ⟨Z, hZ⟩ := d.models J
    obtain ⟨q, ⟨hl, hr⟩, _⟩ := X.extend Z.left Z.right (by rw [Z.kernel]; exact hH)
    refine ⟨Z.Q, hZ, q, ?_⟩
    intro Y hY f
    obtain ⟨g, ⟨h₁, h₂⟩, hu⟩ := Z.extend (X.left ≫ f) (X.right ≫ f)
      (hmin _ (X.post f) (X.realized_post hI d hY f))
    refine ⟨g, X.po.hom_ext (by rw [← Category.assoc, hl, h₁])
      (by rw [← Category.assoc, hr, h₂]), ?_⟩
    intro v hv
    exact hu _ ⟨by rw [← hl, Category.assoc, hv], by rw [← hr, Category.assoc, hv]⟩

include hI d in
theorem Sheets.belongs_iff (hiso : ∀ {Y Z : C}, (Y ≅ Z) → D Y → D Z) :
    D X.Q ↔ HasTop I := by
  rw [← realized_iff_top hI]
  constructor
  · intro hx
    rw [← X.kernel]
    exact (d.geometric hx _ _ (fun _ h ↦ X.kernel.ge (hI.fin h))).realized
      (by rw [X.kernel]; exact hI.fin finite_empty)
  · intro hr
    obtain ⟨J, rfl⟩ := realized_iff.mp hr
    obtain ⟨Z, hZ⟩ := d.models J
    obtain ⟨f, ⟨fl, fr⟩, _⟩ := X.extend Z.left Z.right Z.kernel.ge
    obtain ⟨g, ⟨gl, gr⟩, _⟩ := Z.extend X.left X.right X.kernel.ge
    apply hiso (Y := Z.Q) _ hZ
    exact ⟨g, f, Z.po.hom_ext (by rw [← Category.assoc, gl, fl, Category.comp_id])
      (by rw [← Category.assoc, gr, fr, Category.comp_id]),
      X.po.hom_ext (by rw [← Category.assoc, fl, gl, Category.comp_id])
      (by rw [← Category.assoc, fr, gr, Category.comp_id])⟩

/-- The existence of a quotient in a full subcategory, stated on the
original action. With D constantly true this is the ambient coequalizer. -/
def UniversalQuotient {V Q : C} (D : C → Prop) (σ : V ⟶ V) (q : V ⟶ Q) : Prop :=
  σ ≫ q = q ∧ ∀ (Y : C), D Y → ∀ f : V ⟶ Y, σ ≫ f = f → ∃! g : Q ⟶ Y, q ≫ g = f

theorem reflection_iff_quotient {V U : C} {σ : V ⟶ V} {q : V ⟶ U}
    (hq : UniversalQuotient (fun _ ↦ True) σ q) :
    Reflects D U ↔ ∃ (Q : C) (_ : D Q) (r : V ⟶ Q), UniversalQuotient D σ r := by
  have cancel {Y : C} (a b : U ⟶ Y) (h : q ≫ a = q ≫ b) : a = b := by
    exact (hq.2 Y trivial (q ≫ b) (by rw [← Category.assoc, hq.1])).unique h rfl
  constructor
  · rintro ⟨Q, hQ, p, hp⟩
    refine ⟨Q, hQ, q ≫ p, by rw [← Category.assoc, hq.1], ?_⟩
    intro Y hY f hf
    obtain ⟨u, hu, _⟩ := hq.2 Y trivial f hf
    obtain ⟨g, hg, huniq⟩ := hp Y hY u
    exact ⟨g, by change (q ≫ p) ≫ g = f; rw [Category.assoc, hg, hu], fun v hv ↦ huniq _
                   (cancel _ _ (by
      change (q ≫ p) ≫ v = f at hv
      rw [← Category.assoc, hv, hu]))⟩
  · rintro ⟨Q, hQ, r, hr⟩
    obtain ⟨p, hp, _⟩ := hq.2 Q trivial r hr.1
    refine ⟨Q, hQ, p, ?_⟩
    intro Y hY f
    obtain ⟨g, hg, huniq⟩ := hr.2 Y hY (q ≫ f) (by rw [← Category.assoc, hq.1])
    exact ⟨g, cancel _ _ (by rw [← Category.assoc, hp, hg]), fun v hv ↦ huniq _ (by
      change r ≫ v = q ≫ f
      change p ≫ v = f at hv
      rw [← hp, Category.assoc, hv])⟩

include hI d in
theorem Sheets.categorical_iff {V : C} {σ : V ⟶ V} {q : V ⟶ X.Q}
    (hq : UniversalQuotient (fun _ ↦ True) σ q) :
    (∃ (Q : C) (_ : D Q) (r : V ⟶ Q), UniversalQuotient D σ r) ↔ HasTop (orth I) :=
  (reflection_iff_quotient hq).symm.trans (X.reflects_iff hI d)

include d in
theorem separation (Z : Sheets c omitted) (hiso : ∀ {Y W : C}, (Y ≅ W) → D Y → D W) :
    ¬ D Z.Q ∧ Reflects D Z.Q := by
  rw [Z.belongs_iff omitted_ideal d hiso, Z.reflects_iff omitted_ideal d,
    ← realized_iff_top omitted_ideal, ← least_iff_orth_top]
  exact ⟨strict_separation.1, _, strict_separation.2⟩

end ScottishSixteen.Support
end
