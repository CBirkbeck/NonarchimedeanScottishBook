module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.QuasiSeparated
public import LocalPerfectoid.Questions.Q16.PerfSite
public import LocalPerfectoid.Questions.Q16.ProSite
public import LocalPerfectoid.Questions.Q16.OrbitColimit

/-!
# Problem 16: quotients of diamonds by finite groups

`Statement` is a topological obstruction and does not mention diamonds. The results on
diamonds are in `QuotientExamples` at the end of the file. For `Statement`, every space,
action, kernel and arrow relation used in the target is constructed below.
`OnePoint`, the quotient topology, continuity, compactness and local compactness
are standard Mathlib notions. No project construction or obstruction is imported.

## The problem as posed

Problem 16 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by David
Hansen, 5 January 2016 (wording lightly edited):

Let `X` be a diamond with an action of a finite group `G`. Under what conditions
is the quotient sheaf `X/G` a diamond? Under what conditions does a categorical
quotient exist?

## What was known before

`X/G` is a diamond if `G` acts freely on geometric points. Hansen's comment on the
list cites Proposition 4.3.2 of Weinstein, *Gal(ℚ̄_p/ℚ_p) as a geometric fundamental
group*. For separated algebraic spaces, a categorical quotient by a finite group always
exists (Deligne).

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
universe u v
open Set Topology OnePoint

namespace ScottishBook.Question16

/-- A convergent sequence of two-point sets, and a convergent sequence of its rows. -/
abbrev P := OnePoint (ℕ × Bool)
abbrev A := OnePoint (ℕ × P)

def flipP : P ≃ₜ P :=
  (Equiv.toHomeomorphOfDiscrete (Equiv.prodCongr (Equiv.refl ℕ)
    (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))).onePointCongr

def flip : A ≃ₜ A :=
  ((Homeomorph.refl ℕ).prodCongr flipP).onePointCongr

def row (n : ℕ) (p : P) : A := OnePoint.some (n, p)
def atom (n m : ℕ) (b : Bool) : A := row n (OnePoint.some (m, b))
@[simp] theorem flip_flip (x : A) : flip (flip x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨n, p⟩ := x
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y =>
      obtain ⟨m, b⟩ := y
      cases b <;> rfl

theorem finite_flip {x : A} (h : x ≠ ∞) : flip x ≠ ∞ := by
  intro he
  exact h (flip.injective (he.trans (show ∞ = flip ∞ from rfl)))

def gluing : Setoid (Bool × A) where
  r a b := a = b ∨ (b.1 = !a.1 ∧ b.2 = flip a.2 ∧ a.2 ≠ ∞)
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨h, g, l⟩)
      · exact Or.inl rfl
      exact Or.inr ⟨by rw [h, Bool.not_not], by rw [g, flip_flip], g.symm ▸ finite_flip l⟩
    · rintro a b c (rfl | ⟨h, g, l⟩) hbc
      · exact hbc
      rcases hbc with rfl | ⟨h', g', -⟩
      · exact Or.inr ⟨h, g, l⟩
      exact Or.inl (Prod.ext (by rw [h', h, Bool.not_not]) (by rw [g', g, flip_flip]))

abbrev X := Quotient gluing

def chart (b : Bool) (x : A) : X := Quotient.mk gluing (b, x)

theorem chart_eq {a b : Bool} {x y : A} :
    chart a x = chart b y ↔ (a = b ∧ x = y) ∨ (b = !a ∧ y = flip x ∧ x ≠ ∞) := by
  rw [chart, chart, Quotient.eq]
  exact or_congr ⟨fun h ↦ Prod.mk.inj h, fun h ↦ Prod.ext h.1 h.2⟩ Iff.rfl

def act : X → X :=
  Quotient.lift (fun a ↦ chart (!a.1) a.2) (by
    rintro a b (rfl | ⟨h, g, l⟩)
    · rfl
    exact chart_eq.mpr (Or.inr ⟨congrArg Bool.not h, g, l⟩))

theorem invariant_agrees_on_rows {Y : Type*} (g : X → Y) (h : ∀ z, g (act z) = g z)
    (n : ℕ) (p : P) : g (chart false (row n p)) = g (chart false (row n (flipP p))) := by
  have he : chart false (row n p) = chart true (row n (flipP p)) :=
    chart_eq.mpr (Or.inr ⟨rfl, rfl, OnePoint.coe_ne_infty _⟩)
  rw [he]
  exact h (chart false (row n (flipP p)))

/-- A discrete coordinate for each nonidentity arrow. Only finitely many
points of each row receive its exceptional value n + 1. -/
def index (k : ℕ → ℕ) (x : A) : ℕ :=
  x.elim 0 fun z ↦ z.2.elim 0 fun y ↦ if y.1 < k z.1 then z.1 + 1 else 0

/-- An identity arrow, or the arrow to the point obtained by the involution. -/
def rel (k : ℕ → ℕ) (x y : A) (i : ℕ) : Prop :=
  (y = x ∧ i = 0) ∨ (y = flip x ∧ i = index k x)

/-- This subtype of a product carries its actual subspace topology. -/
abbrev Arrow (k : ℕ → ℕ) :=
  {p : (A × A) × ℕ // rel k p.1.1 p.1.2 p.2}

def endpoints {k : ℕ → ℕ} (a : Arrow k) : A × A := a.val.1

/-- Equal points after applying the compact cover. -/
abbrev Diagonal {V : Type u} (f : V → A) :=
  {p : V × V // f p.1 = f p.2}

/-- Pairs above a point of row n and its translate. -/
abbrev RowPairs {V : Type u} (f : V → A) (n : ℕ) :=
  {p : (V × V) × P // f p.1.1 = row n p.2 ∧ f p.1.2 = row n (flipP p.2)}

/-- The set-theoretic kernel of the invariant map pulled back to the cover.
The target separately quantifies over locally compact topologies on this set. -/
def Kernel {V : Type u} {Y : Type v} (f : V → A) (q : X → Y) :=
  {p : V × V // q (chart false (f p.1)) = q (chart false (f p.2))}

def kernelDiagonal {V : Type u} {Y : Type v} (f : V → A) (q : X → Y)
    (x : Diagonal f) : Kernel f q :=
  ⟨x.val, congrArg (fun a ↦ q (chart false a)) x.property⟩

def kernelRow {V : Type u} {Y : Type v} (f : V → A) (q : X → Y)
    (h : ∀ z, q (act z) = q z) (n : ℕ) (x : RowPairs f n) : Kernel f q :=
  ⟨x.val.1, by
    rw [x.property.1, x.property.2]
    exact invariant_agrees_on_rows q h n x.val.2⟩

/-- Every compact cover and every eligible locally compact kernel topology
fails to admit a compatible continuous map to at least one arrow relation. -/
def Statement : Prop :=
  ∀ {V : Type u} [TopologicalSpace V] [CompactSpace V] (f : V → A)
      {Y : Type v} (q : X → Y)
      (_hf : Continuous f) (_hs : Function.Surjective f)
      (h : ∀ z, q (act z) = q z)
      [TopologicalSpace (Kernel f q)] [LocallyCompactSpace (Kernel f q)]
      (_hd : Continuous (kernelDiagonal f q)) (_hr : ∀ n, Continuous (kernelRow f q h n)),
    ∃ k : ℕ → ℕ, ¬ ∃ c : Kernel f q → Arrow k, Continuous c ∧
      ∀ x, endpoints (c x) = (f x.val.1, f x.val.2)

/-! ## Quotients of diamonds

The test objects are the perfectoid spaces of characteristic `p`, with the pro-étale or the
v-topology generated by affinoid perfectoid spaces. A diamond is a sheaf with an atlas of
affinoid perfectoid spaces whose pairwise relations are perfectoid with pro-étale projections
(Scholze, *Étale cohomology of diamonds*, Definitions 7.8, 11.1 and 11.2). The quotient sheaf
and the categorical quotient are the colimits of the action in sheaves and in diamonds.
-/

namespace Diamonds
open CategoryTheory Limits Opposite TauCeti ScottishSixteen.Support ScottishSixteen.Support.Perf

variable {p : ℕ} [Fact p.Prime]

/-- Open immersions of adic spaces. -/
def IsOpenImmersion {X Y : AdicSpace.{0}} (f : X ⟶ Y) : Prop :=
  PreAdicSpace.IsOpenImmersion f.hom

/-- A cofiltered limit of affinoid perfectoid spaces étale over the target. -/
def AffinoidProEtale {U V : Aff p} (f : U ⟶ V) : Prop :=
  ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I)
      (D : I ⥤ Aff p) (c : Cone D) (e : c.pt ≅ U)
      (d : ∀ i, D.obj i ⟶ V), Nonempty (IsLimit c) ∧
    (∀ i, AdicSpace.IsEtaleLocalDescription ((Perf.forget p).map (d i))) ∧
    (∀ {i j} (h : i ⟶ j), D.map h ≫ d j = d i) ∧
    ∀ i, c.π.app i ≫ d i = e.hom ≫ f

/-- Locally on the source and the target the map is affinoid pro-étale. -/
def ProEtale {V : Aff p} {R : AdicSpace.{0}} (f : R ⟶ V.space) : Prop :=
  ∀ z : R.obj, ∃ (U W : Aff p) (u : U.space ⟶ R) (w : W.space ⟶ V.space) (g : U ⟶ W),
    IsOpenImmersion u ∧ z ∈ Set.range u.hom.base ∧ IsOpenImmersion w ∧
      u ≫ f = (Perf.forget p).map g ≫ w ∧ AffinoidProEtale g

variable {J : GrothendieckTopology (Aff p)} (Y : Sheaf (Space.topology J) (Type 1))

/-- Two maps into charts have the same image in the sheaf. -/
def Agree {U V : Aff p} (x : Y.obj.obj (op ((Space.affine p).obj U)))
    (y : Y.obj.obj (op ((Space.affine p).obj V))) (T : Space p)
    (a : T.adic ⟶ U.space) (b : T.adic ⟶ V.space) : Prop :=
  Y.obj.map (show T ⟶ (Space.affine p).obj U from a).op x =
    Y.obj.map (show T ⟶ (Space.affine p).obj V from b).op y

/-- The relation between two charts is a perfectoid space with pro-étale projections. -/
def AtlasPair {U V : Aff p} (x : Y.obj.obj (op ((Space.affine p).obj U)))
    (y : Y.obj.obj (op ((Space.affine p).obj V))) : Prop :=
  ∃ (R : Space p) (s : R.adic ⟶ U.space) (t : R.adic ⟶ V.space),
    ProEtale s ∧ ProEtale t ∧
    (∀ (Z : Space p) (g : Z.adic ⟶ R.adic), Agree Y x y Z (g ≫ s) (g ≫ t)) ∧
    ∀ (Z : Space p) (a : Z.adic ⟶ U.space) (b : Z.adic ⟶ V.space),
      Agree Y x y Z a b → ∃! g : Z.adic ⟶ R.adic, g ≫ s = a ∧ g ≫ t = b

/-- Every section of the sheaf lifts to the charts locally. -/
def Covers {ι : Type} (U : ι → Aff p) (v : ∀ i, Y.obj.obj (op ((Space.affine p).obj (U i)))) :
    Prop :=
  ∀ (T : Space p) (z : Y.obj.obj (op T)), ∃ S : Sieve T, S ∈ Space.topology J T ∧
    ∀ (Z : Space p) (k : Z ⟶ T), S k → ∃ i, ∃ a : Z ⟶ (Space.affine p).obj (U i),
      Y.obj.map k.op z = Y.obj.map a.op (v i)

/-- A quotient of a perfectoid space by a pro-étale equivalence relation, in terms of charts. -/
def Diamond : Prop :=
  ∃ (ι : Type) (U : ι → Aff p) (v : ∀ i, Y.obj.obj (op ((Space.affine p).obj (U i)))),
    Covers Y U v ∧ ∀ i j, AtlasPair Y (v i) (v j)

/-- A faithful action of the group of order two on a diamond for which neither the sheaf
quotient is a diamond nor a quotient exists in the category of diamonds. -/
def NoQuotient (J : GrothendieckTopology (Aff p)) : Prop :=
  ∃ (X : Sheaf (Space.topology J) (Type 1)) (hX : Diamond X)
      (ρ : Multiplicative (ZMod 2) →* End X),
    Function.Injective ρ ∧ ¬ Diamond (colimit (SingleObj.functor ρ)) ∧
      ¬ HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX))

/-- A faithful action of the group of order two on a diamond for which a quotient exists in
the category of diamonds although the sheaf quotient is not a diamond. -/
def CategoricalQuotientOnly (J : GrothendieckTopology (Aff p)) : Prop :=
  ∃ (X : Sheaf (Space.topology J) (Type 1)) (hX : Diamond X)
      (ρ : Multiplicative (ZMod 2) →* End X),
    Function.Injective ρ ∧ ¬ Diamond (colimit (SingleObj.functor ρ)) ∧
      HasColimit (SingleObj.functor (Orbit.restrict (D := Diamond) ρ hX))

end Diamonds

open ScottishSixteen.Support.Perf in
/-- Both phenomena occur at every prime, for pro-étale sheaves and for v-sheaves. -/
def QuotientExamples : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (Diamonds.NoQuotient (proTopology p) ∧ Diamonds.NoQuotient (vTopology p)) ∧
    Diamonds.CategoricalQuotientOnly (proTopology p) ∧
      Diamonds.CategoricalQuotientOnly (vTopology p)

end ScottishBook.Question16
end
