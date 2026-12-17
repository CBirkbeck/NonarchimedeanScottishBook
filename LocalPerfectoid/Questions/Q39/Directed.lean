module

public import LocalPerfectoid.Questions.Q39.Continuity
public import Mathlib.Algebra.Colimit.Module

/-!
# Directed colimits of Mayer–Vietoris sequences

A pair of compact opens of a spectral limit may descend to a common model
only after refinement. We construct the direct limit cohomology system
when the restriction and connecting maps are compatible with the
transitions only eventually, and the exactness assertions for each
fixed pair also hold only eventually.
We express comparison with a fixed target in terms of actual classes at
individual stages.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Continuity

open Filter TopologicalSpace
open scoped Classical
universe u v w t

variable {ι : Type t} [Preorder ι]

/-- A directed family of abelian groups. -/
structure Family (ι : Type t) [Preorder ι] where
  G : ι → AddCommGrpCat.{v}
  tr (i j : ι) : i ≤ j → G i →+ G j
  id (i : ι) (x : G i) : tr i i le_rfl x = x
  comp (i j k : ι) (h : i ≤ j) (g : j ≤ k) (x : G i) :
    tr j k g (tr i j h x) = tr i k (h.trans g) x

namespace Family

variable (A : Family.{v, t} ι)

abbrev L := AddCommGroup.DirectLimit (fun i ↦ ↥(A.G i)) A.tr

def cls (i : ι) : A.G i →+ A.L :=
  AddCommGroup.DirectLimit.of (fun i ↦ ↥(A.G i)) A.tr i

theorem cls_tr {i j : ι} (h : i ≤ j) (x : A.G i) :
    A.cls j (A.tr i j h x) = A.cls i x :=
  AddCommGroup.DirectLimit.of_f (G := fun i ↦ ↥(A.G i)) (f := A.tr) h x

variable [IsDirectedOrder ι]

theorem zero_exact {i : ι} {x : A.G i} (h : A.cls i x = 0) :
    ∃ j, ∃ g : i ≤ j, A.tr i j g x = 0 := by
  let _ : DirectedSystem (fun i ↦ ↥(A.G i)) (fun i j h ↦ A.tr i j h) :=
    ⟨fun {i} ↦ A.id i, fun {k j i} ↦ A.comp i j k⟩
  exact AddCommGroup.DirectLimit.of.zero_exact (G := fun i ↦ ↥(A.G i)) (f := A.tr) i x h

theorem eq_exact {i : ι} {x y : A.G i} (h : A.cls i x = A.cls i y) :
    ∃ j, ∃ g : i ≤ j, A.tr i j g x = A.tr i j g y := by
  obtain ⟨j, g, hg⟩ := A.zero_exact (i := i) (x := x - y) (by rw [map_sub, h, sub_self])
  exact ⟨j, g, sub_eq_zero.mp ((map_sub _ _ _).symm.trans hg)⟩

variable [Nonempty ι]

theorem exists_late (x : A.L) {P : ι → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∃ (i : ι) (a : A.G i), P i ∧ A.cls i a = x := by
  refine AddCommGroup.DirectLimit.induction_on x ?_
  intro i a
  obtain ⟨j, hj, g⟩ := (hp.and (eventually_ge_atTop i)).exists
  exact ⟨j, A.tr i j g a, hj, A.cls_tr g a⟩

theorem exists_pair (B : Family.{w, t} ι) (x : A.L) (y : B.L)
    {P : ι → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∃ (i : ι) (a : A.G i) (b : B.G i), P i ∧ A.cls i a = x ∧ B.cls i b = y := by
  obtain ⟨i, a, _, rfl⟩ := A.exists_late x hp
  obtain ⟨j, b, ⟨hj, g⟩, rfl⟩ := B.exists_late y (hp.and (eventually_ge_atTop i))
  exact ⟨j, A.tr i j g a, b, hj, A.cls_tr g a, rfl⟩

/-- An eventually compatible family induces a homomorphism on the
whole directed colimit, by first moving each representative far enough. -/
theorem lift_late {H : Type*} [AddCommGroup H] (f : ∀ i, A.G i →+ H)
    (hf : ∀ᶠ i in atTop, ∀ j (h : i ≤ j) (x : A.G i), f j (A.tr i j h x) = f i x) :
    ∃ F : A.L →+ H, ∀ᶠ i in atTop, ∀ x, F (A.cls i x) = f i x := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hf
  choose j hi hj using (fun i : ι ↦ exists_ge_ge i k)
  let g (i : ι) := (f (j i)).comp (A.tr i (j i) (hi i))
  have e (i l : ι) (h : j i ≤ l) (x : A.G i) :
      g i x = f l (A.tr i l ((hi i).trans h) x) := by
    rw [← A.comp]
    exact (hk _ (hj i) _ h _).symm
  have hg (i i' : ι) (h : i ≤ i') (x : A.G i) : g i' (A.tr i i' h x) = g i x := by
    obtain ⟨l, hl, hl'⟩ := exists_ge_ge (j i) (j i')
    rw [e i' l hl', e i l hl, A.comp]
  refine ⟨AddCommGroup.DirectLimit.lift _ A.tr H g hg, ?_⟩
  filter_upwards [eventually_ge_atTop k] with i h x
  exact (AddCommGroup.DirectLimit.lift_of H g hg i x).trans (hk i h _ (hi i) x)

end Family

variable {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X]

/-- A system over compact opens whose Mayer–Vietoris sequences become
exact on sufficiently late models, for each fixed pair and degree. -/
structure Stages (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]
    (ι : Type t) [Preorder ι] where
  A : ℕ → CompactOpens X → Family.{v, t} ι
  res (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) (i : ι) : (A q V).G i →+ (A q U).G i
  natural (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) :
    ∀ᶠ i in atTop, ∀ j (g : i ≤ j) (x : (A q V).G i),
      res q h j ((A q V).tr i j g x) = (A q U).tr i j g (res q h i x)
  refl (q : ℕ) (U : CompactOpens X) :
    ∀ᶠ i in atTop, ∀ x : (A q U).G i, res q le_rfl i x = x
  trans (q : ℕ) {U V W : CompactOpens X} (h : U ≤ V) (g : V ≤ W) :
    ∀ᶠ i in atTop, ∀ x : (A q W).G i, res q h i (res q g i x) = res q (h.trans g) i x
  bot (q : ℕ) : ∀ᶠ i in atTop, ∀ x : (A q ⊥).G i, x = 0
  separated (U V : CompactOpens X) : ∀ᶠ i in atTop, ∀ x : (A 0 (U ⊔ V)).G i,
    res 0 (le_sup_left : U ≤ U ⊔ V) i x = 0 → res 0 (le_sup_right : V ≤ U ⊔ V) i x = 0 → x = 0
  glue (q : ℕ) (U V : CompactOpens X) :
    ∀ᶠ i in atTop, ∀ (x : (A q U).G i) (y : (A q V).G i),
      res q (inf_le_left : U ⊓ V ≤ U) i x = res q inf_le_right i y →
      ∃ z : (A q (U ⊔ V)).G i, res q le_sup_left i z = x ∧ res q le_sup_right i z = y
  δ (q : ℕ) (U V : CompactOpens X) (i : ι) : (A q (U ⊓ V)).G i →+ (A (q + 1) (U ⊔ V)).G i
  δ_natural (q : ℕ) (U V : CompactOpens X) :
    ∀ᶠ i in atTop, ∀ j (g : i ≤ j) (x : (A q (U ⊓ V)).G i),
      δ q U V j ((A q (U ⊓ V)).tr i j g x) = (A (q + 1) (U ⊔ V)).tr i j g (δ q U V i x)
  exact_inf (q : ℕ) (U V : CompactOpens X) : ∀ᶠ i in atTop, ∀ z : (A q (U ⊓ V)).G i,
    δ q U V i z = 0 ↔ ∃ (x : (A q U).G i) (y : (A q V).G i),
      res q inf_le_left i x - res q inf_le_right i y = z
  exact_sup (q : ℕ) (U V : CompactOpens X) : ∀ᶠ i in atTop, ∀ z : (A (q + 1) (U ⊔ V)).G i,
    res (q + 1) (le_sup_left : U ≤ U ⊔ V) i z = 0 →
    res (q + 1) (le_sup_right : V ≤ U ⊔ V) i z = 0 → ∃ x, δ q U V i x = z

namespace Stages
variable (D : Stages.{u, v, t} X ι)

variable [Nonempty ι] [IsDirectedOrder ι]

theorem exists_restriction (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) :
    ∃ r : (D.A q V).L →+ (D.A q U).L,
    ∀ᶠ i in atTop, ∀ x, r ((D.A q V).cls i x) = (D.A q U).cls i (D.res q h i x) := by
  apply (D.A q V).lift_late (fun i ↦ ((D.A q U).cls i).comp (D.res q h i))
  filter_upwards [D.natural q h] with i hn j g x
  rw [AddMonoidHom.comp_apply, hn j g x, Family.cls_tr]
  rfl

/-- Restrictions on the limit use only the values at late stages. -/
def restriction (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) :=
  (D.exists_restriction q h).choose

theorem restriction_cls (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) :
    ∀ᶠ i in atTop, ∀ x, D.restriction q h ((D.A q V).cls i x) =
      (D.A q U).cls i (D.res q h i x) :=
  (D.exists_restriction q h).choose_spec

theorem exists_boundary (q : ℕ) (U V : CompactOpens X) :
    ∃ δ : (D.A q (U ⊓ V)).L →+ (D.A (q + 1) (U ⊔ V)).L,
    ∀ᶠ i in atTop, ∀ x, δ ((D.A q (U ⊓ V)).cls i x) =
      (D.A (q + 1) (U ⊔ V)).cls i (D.δ q U V i x) := by
  apply (D.A q (U ⊓ V)).lift_late
    (fun i ↦ ((D.A (q + 1) (U ⊔ V)).cls i).comp (D.δ q U V i))
  filter_upwards [D.δ_natural q U V] with i h j g x
  rw [AddMonoidHom.comp_apply, h j g x, Family.cls_tr]
  rfl

/-- Connecting maps on the limit only use the values at late stages. -/
def boundary (q : ℕ) (U V : CompactOpens X) := (D.exists_boundary q U V).choose

theorem boundary_cls (q : ℕ) (U V : CompactOpens X) :
    ∀ᶠ i in atTop, ∀ x, D.boundary q U V ((D.A q (U ⊓ V)).cls i x) =
      (D.A (q + 1) (U ⊔ V)).cls i (D.δ q U V i x) :=
  (D.exists_boundary q U V).choose_spec

/-- Two vanishings in the colimit hold at a single sufficiently late
stage, where any prescribed eventual property can also be imposed. -/
theorem pair_zero (q : ℕ) (U V : CompactOpens X) (z : (D.A q (U ⊔ V)).L)
    (hu : D.restriction q (le_sup_left : U ≤ U ⊔ V) z = 0)
    (hv : D.restriction q (le_sup_right : V ≤ U ⊔ V) z = 0)
    {P : ι → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∃ (i : ι) (a : (D.A q (U ⊔ V)).G i), P i ∧ (D.A q (U ⊔ V)).cls i a = z ∧
      D.res q (le_sup_left : U ≤ U ⊔ V) i a = 0 ∧ D.res q (le_sup_right : V ≤ U ⊔ V) i a = 0 := by
  obtain ⟨i, a, ⟨⟨hl, hr⟩, hnl, hnr⟩, rfl⟩ := (D.A q (U ⊔ V)).exists_late z
    (((D.restriction_cls q (le_sup_left : U ≤ U ⊔ V)).and
      (D.restriction_cls q (le_sup_right : V ≤ U ⊔ V))).and
    ((D.natural q (le_sup_left : U ≤ U ⊔ V)).and (D.natural q (le_sup_right : V ≤ U ⊔ V))))
  rw [hl] at hu
  rw [hr] at hv
  obtain ⟨j, g, hj⟩ := (D.A q U).zero_exact hu
  obtain ⟨k, h, hk⟩ := (D.A q V).zero_exact hv
  obtain ⟨l, ⟨hl, gj⟩, gk⟩ := ((hp.and (eventually_ge_atTop j)).and (eventually_ge_atTop k)).exists
  refine ⟨l, _, hl, Family.cls_tr _ (g.trans gj) a, ?_, ?_⟩
  · rw [hnl, ← Family.comp _ i j l g gj, hj, map_zero]
  · rw [hnr, ← Family.comp _ i k l h gk, hk, map_zero]

theorem lift_pair (q : ℕ) (U V : CompactOpens X) (x : (D.A q U).L) (y : (D.A q V).L)
    (h : D.restriction q (inf_le_left : U ⊓ V ≤ U) x = D.restriction q inf_le_right y) :
    ∃ z : (D.A q (U ⊔ V)).L, D.restriction q le_sup_left z = x ∧
      D.restriction q le_sup_right z = y := by
  obtain ⟨i, a, b, ⟨⟨hl, hr⟩, hnl, hnr⟩, rfl, rfl⟩ := (D.A q U).exists_pair (D.A q V) x y
    (((D.restriction_cls q (inf_le_left : U ⊓ V ≤ U)).and
      (D.restriction_cls q (inf_le_right : U ⊓ V ≤ V))).and
    ((D.natural q (inf_le_left : U ⊓ V ≤ U)).and (D.natural q (inf_le_right : U ⊓ V ≤ V))))
  rw [hl, hr] at h
  obtain ⟨j, g, hj⟩ := (D.A q (U ⊓ V)).eq_exact h
  obtain ⟨k, ⟨hk, f⟩, h₁, h₂⟩ := (((D.glue q U V).and (eventually_ge_atTop j)).and
    ((D.restriction_cls q (le_sup_left : U ≤ U ⊔ V)).and
      (D.restriction_cls q (le_sup_right : V ≤ U ⊔ V)))).exists
  obtain ⟨z, hz, hz'⟩ := hk ((D.A q U).tr i k (g.trans f) a)
    ((D.A q V).tr i k (g.trans f) b) (by
      rw [hnl, hnr, ← Family.comp _ i j k g f, ← Family.comp _ i j k g f, hj])
  exact ⟨(D.A q (U ⊔ V)).cls k z, by rw [h₁, hz, Family.cls_tr],
    by rw [h₂, hz', Family.cls_tr]⟩

theorem boundary_exact (q : ℕ) (U V : CompactOpens X) (z : (D.A q (U ⊓ V)).L) :
    D.boundary q U V z = 0 ↔ ∃ (x : (D.A q U).L) (y : (D.A q V).L),
      D.restriction q inf_le_left x - D.restriction q inf_le_right y = z := by
  constructor
  · intro h
    obtain ⟨i, a, ⟨hc, hn⟩, rfl⟩ := (D.A q (U ⊓ V)).exists_late z
      ((D.boundary_cls q U V).and (D.δ_natural q U V))
    rw [hc] at h
    obtain ⟨j, g, hj⟩ := (D.A (q + 1) (U ⊔ V)).zero_exact h
    obtain ⟨k, ⟨hk, f⟩, h₁, h₂⟩ := (((D.exact_inf q U V).and (eventually_ge_atTop j)).and
      ((D.restriction_cls q (inf_le_left : U ⊓ V ≤ U)).and
        (D.restriction_cls q (inf_le_right : U ⊓ V ≤ V)))).exists
    obtain ⟨x, y, he⟩ := (hk ((D.A q (U ⊓ V)).tr i k (g.trans f) a)).mp
      (by rw [hn, ← Family.comp _ i j k g f, hj, map_zero])
    refine ⟨(D.A q U).cls k x, (D.A q V).cls k y, ?_⟩
    rw [h₁, h₂, ← map_sub, he, Family.cls_tr]
  · rintro ⟨x, y, rfl⟩
    obtain ⟨i, a, b, ⟨⟨hc, he⟩, h₁, h₂⟩, rfl, rfl⟩ := (D.A q U).exists_pair (D.A q V) x y
      (((D.boundary_cls q U V).and (D.exact_inf q U V)).and
      ((D.restriction_cls q (inf_le_left : U ⊓ V ≤ U)).and
        (D.restriction_cls q (inf_le_right : U ⊓ V ≤ V))))
    rw [h₁, h₂, ← map_sub, hc,
      (he _).mpr ⟨a, b, rfl⟩, map_zero]

/-- The Mayer–Vietoris system on the directed colimit. -/
def system : System.{u, max v t} X where
  G q U := AddCommGrpCat.of (D.A q U).L
  res q {_ _} h := D.restriction q h
  refl q U x := by
    obtain ⟨i, a, ⟨hr, he⟩, rfl⟩ := (D.A q U).exists_late x
      ((D.restriction_cls q (le_refl U)).and (D.refl q U))
    rw [hr, he]
  trans q {_ _ W} h g x := by
    obtain ⟨i, a, ⟨⟨h₁, h₂⟩, h₃, he⟩, rfl⟩ := (D.A q W).exists_late x
      (((D.restriction_cls q h).and (D.restriction_cls q g)).and
        ((D.restriction_cls q (h.trans g)).and (D.trans q h g)))
    rw [h₂, h₁, h₃, he]
  bot q x := by
    obtain ⟨i, a, hi, rfl⟩ := (D.A q ⊥).exists_late x (D.bot q)
    rw [hi a, map_zero]
  separated U V x hu hv := by
    obtain ⟨i, a, hi, rfl, ha, hb⟩ := D.pair_zero 0 U V x hu hv (D.separated U V)
    rw [hi a ha hb, map_zero]
  glue := D.lift_pair
  δ := D.boundary
  exact_inf := D.boundary_exact
  exact_sup q U V z hu hv := by
    obtain ⟨i, a, ⟨hc, he⟩, rfl, ha, hb⟩ := D.pair_zero (q + 1) U V z hu hv
      ((D.boundary_cls q U V).and (D.exact_sup q U V))
    obtain ⟨x, hx⟩ := he a ha hb
    exact ⟨(D.A q (U ⊓ V)).cls i x, by rw [hc, hx]⟩

/-- Positive-degree local vanishing, tested on representatives. A
further refinement after shrinking the compact open is allowed. -/
def LocalZero : Prop :=
  ∀ (p : ℕ) (W : CompactOpens X) (i : ι) (z : (D.A (p + 1) W).G i), ∀ x ∈ W,
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∀ᶠ j in atTop, ∀ g : i ≤ j, D.res (p + 1) h j ((D.A (p + 1) W).tr i j g z) = 0

theorem locallyZero (h : D.LocalZero) : LocallyZero D.system := by
  intro p W z x hx
  obtain ⟨i, a, _, ha⟩ := (D.A (p + 1) W).exists_late z (Eventually.of_forall (fun _ ↦ True.intro))
  obtain ⟨U, g, hxU, hz₁⟩ := h p W i a x hx
  refine ⟨U, g, hxU, ?_⟩
  obtain ⟨j, ⟨hj, hr⟩, e⟩ := ((hz₁.and (D.restriction_cls (p + 1) g)).and
    (eventually_ge_atTop i)).exists
  change D.restriction (p + 1) g z = 0
  rw [← ha, ← Family.cls_tr _ e, hr, hj e, map_zero]

/-- A compatible family of maps into a fixed system. Compatibility with
the boundary is needed only on sufficiently late models. -/
structure Cocone (T : System.{u, w} X) where
  map (q : ℕ) (W : CompactOpens X) (i : ι) : (D.A q W).G i →+ T.G q W
  compatible (q : ℕ) (W : CompactOpens X) (i j : ι) (g : i ≤ j) (x : (D.A q W).G i) :
    map q W j ((D.A q W).tr i j g x) = map q W i x
  natural (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) :
    ∀ᶠ i in atTop, ∀ x : (D.A q V).G i, map q U i (D.res q h i x) = T.res q h (map q V i x)
  boundary (q : ℕ) (U V : CompactOpens X) : ∀ᶠ i in atTop, ∀ x : (D.A q (U ⊓ V)).G i,
    map (q + 1) (U ⊔ V) i (D.δ q U V i x) = T.δ q U V (map q (U ⊓ V) i x)

namespace Cocone

variable {D} {T : System.{u, w} X} (f : D.Cocone T)

/-- Map out of the direct limit at an individual compact open. -/
def fromLimit (q : ℕ) (W : CompactOpens X) : (D.A q W).L →+ T.G q W :=
  AddCommGroup.DirectLimit.lift (fun i ↦ ↥((D.A q W).G i)) (D.A q W).tr _
    (f.map q W) (f.compatible q W)

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem fromLimit_cls (q : ℕ) (W : CompactOpens X) (i : ι) (x : (D.A q W).G i) :
    f.fromLimit q W ((D.A q W).cls i x) = f.map q W i x :=
  AddCommGroup.DirectLimit.lift_of _ (f.map q W) (f.compatible q W) i x

/-- Comparison on the colimit, respecting Mayer–Vietoris. -/
def comparison : Comparison D.system T where
  map := f.fromLimit
  natural q {U V} h x := by
    obtain ⟨i, a, ⟨hr, hn⟩, ha⟩ := (D.A q V).exists_late x
      ((D.restriction_cls q h).and (f.natural q h))
    change f.fromLimit q U (D.restriction q h x) = T.res q h (f.fromLimit q V x)
    rw [← ha, hr, fromLimit_cls, fromLimit_cls, hn]
  boundary q U V x := by
    obtain ⟨i, a, ⟨hc, hb⟩, ha⟩ := (D.A q (U ⊓ V)).exists_late x
      ((D.boundary_cls q U V).and (f.boundary q U V))
    change f.fromLimit (q + 1) (U ⊔ V) (D.boundary q U V x) =
      T.δ q U V (f.fromLimit q (U ⊓ V) x)
    rw [← ha, hc, fromLimit_cls, fromLimit_cls, hb]

/-- A representative mapping to zero dies locally after refinement. -/
def LocalKernel (q : ℕ) : Prop :=
  ∀ (W : CompactOpens X) (i : ι) (z : (D.A q W).G i), f.map q W i z = 0 →
    ∀ x ∈ W, ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∀ᶠ j in atTop, ∀ g : i ≤ j, D.res q h j ((D.A q W).tr i j g z) = 0

/-- A class of the target lifts locally from a single stage. -/
def LocalLift (q : ℕ) : Prop :=
  ∀ (W : CompactOpens X) (z : T.G q W), ∀ x ∈ W,
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧
      ∃ (i : ι) (a : (D.A q U).G i), f.map q U i a = T.res q h z

theorem localKernel {q : ℕ} (h : f.LocalKernel q) : f.comparison.LocalKernel q := by
  intro W z hz x hx
  obtain ⟨i, a, _, ha⟩ := (D.A q W).exists_late z (Eventually.of_forall (fun _ ↦ True.intro))
  change f.fromLimit q W z = 0 at hz
  rw [← ha, f.fromLimit_cls] at hz
  obtain ⟨U, g, hxU, hz₁⟩ := h W i a hz x hx
  refine ⟨U, g, hxU, ?_⟩
  obtain ⟨j, ⟨hj, hr⟩, e⟩ := ((hz₁.and (D.restriction_cls q g)).and
    (eventually_ge_atTop i)).exists
  change D.restriction q g z = 0
  rw [← ha, ← Family.cls_tr _ e, hr, hj e, map_zero]

theorem localLift {q : ℕ} (h : f.LocalLift q) : f.comparison.LocalLift q := by
  intro W z x hx
  obtain ⟨U, g, hxU, i, a, ha⟩ := h W z x hx
  exact ⟨U, g, hxU, (D.A q U).cls i a, (f.fromLimit_cls q U i a).trans ha⟩

theorem bijective (h : ∀ q, f.LocalKernel q) (g : ∀ q, f.LocalLift q)
    (q : ℕ) (W : CompactOpens X) : Function.Bijective (f.fromLimit q W) :=
  f.comparison.bijective (fun q ↦ f.localKernel (h q)) (fun q ↦ f.localLift (g q)) q W

/-- It suffices to test local kernel and lifting on sections provided the
positive-degree classes vanish locally on both sides. -/
theorem bijective_of_zero (hs : D.LocalZero) (ht : LocallyZero T)
    (hk : f.LocalKernel 0) (hl : f.LocalLift 0) (q : ℕ) (W : CompactOpens X) :
    Function.Bijective (f.fromLimit q W) :=
  f.comparison.bijective_of_zero (D.locallyZero hs) ht (f.localKernel hk) (f.localLift hl) q W

/-- Representatives and detection of zero without quantifying over
elements of a colimit. -/
theorem stagewise (hs : D.LocalZero) (ht : LocallyZero T)
    (hk : f.LocalKernel 0) (hl : f.LocalLift 0) (q : ℕ) (W : CompactOpens X) :
    (∀ y, ∃ i x, f.map q W i x = y) ∧
      (∀ i x, f.map q W i x = 0 ↔ ∃ j g, (D.A q W).tr i j g x = 0) := by
  have hb := f.bijective_of_zero hs ht hk hl q W
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := hb.2 y
    obtain ⟨i, x, _, rfl⟩ := (D.A q W).exists_late z (Eventually.of_forall (fun _ ↦ True.intro))
    exact ⟨i, x, (f.fromLimit_cls q W i x).symm⟩
  · intro i x
    constructor
    · intro h
      exact (D.A q W).zero_exact (hb.1 (by rw [f.fromLimit_cls, h, map_zero]))
    · rintro ⟨j, g, h⟩
      rw [← f.compatible q W i j g, h, map_zero]

section Global

open CategoryTheory

variable [CompactSpace X] {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (a : D.Cocone (sheafSystem F))

/-- The map from stage representatives into global sheaf cohomology. -/
def globalMap (q : ℕ) (i : ι) : (D.A q ⊤).G i →+ F.H q :=
  ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X)
    q Limits.isTerminalTop).hom.app F).hom.comp (a.map q ⊤ i)

/-- The two properties needed to pass from the reduced comparison to
the integral one. Only degree-zero comparisons are required locally. -/
theorem global_comparison [PrespectralSpace X] (hs : D.LocalZero)
    (hk : a.LocalKernel 0) (hl : a.LocalLift 0) (q : ℕ) :
    (∀ y, ∃ i x, a.globalMap q i x = y) ∧
      (∀ i x, a.globalMap q i x = 0 ↔ ∃ j g, (D.A q ⊤).tr i j g x = 0) := by
  let e := (Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X)
    q Limits.isTerminalTop).hom.app F
  have he : Function.Bijective e := ConcreteCategory.bijective_of_isIso e
  obtain ⟨lift, detect⟩ := a.stagewise hs (sheaf_locallyZero F) hk hl q ⊤
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := he.2 y
    obtain ⟨i, x, h⟩ := lift z
    exact ⟨i, x, congrArg e h⟩
  · intro i x
    exact Iff.trans (show e (a.map q ⊤ i x) = 0 ↔ a.map q ⊤ i x = 0 from
      ⟨fun h ↦ he.1 (h.trans (map_zero e.hom).symm), fun h ↦ (congrArg e h).trans (map_zero e.hom)⟩)
      (detect i x)

end Global
end Cocone
end Stages
end ScottishThirtyNine.Continuity
end
