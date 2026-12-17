module

public import LocalPerfectoid.Questions.Q39.MayerVietoris
public import Mathlib.Topology.Spectral.Prespectral
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Cohomological comparison by Mayer–Vietoris

A comparison of cohomology systems on the compact opens of a
quasi-separated space is bijective if it is locally surjective and
its kernel vanishes locally. The source can for instance be a filtered
colimit of cohomology groups on models. No comparison on global sections
is needed. Positive-degree classes of an ordinary sheaf vanish locally,
so in that case only the local comparison in degree zero is needed,
along with local vanishing of positive-degree classes in the source.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Continuity

open CategoryTheory CategoryTheory.Abelian TopologicalSpace

universe u v w

variable {X : Type u} [TopologicalSpace X]

/-- Induction over a finite subcover, including the empty cover. -/
theorem compact_induction (W : CompactOpens X) (P : CompactOpens X → Prop)
    (empty : P ⊥) (cover : ∀ x ∈ W, ∃ U : CompactOpens X, U ≤ W ∧ x ∈ U ∧ P U)
    (glue : ∀ U V, P U → P V → P (U ⊔ V)) : P W := by
  classical
  let ι := {U : CompactOpens X // U ≤ W ∧ P U}
  obtain ⟨s, hs⟩ := W.isCompact.elim_finite_subcover (fun i : ι ↦ (i.val : Set X))
    (fun i ↦ i.val.isOpen) (by
      intro x hx
      obtain ⟨U, h, hxU, hp⟩ := cover x hx
      exact Set.mem_iUnion.mpr ⟨⟨U, h, hp⟩, hxU⟩)
  have e : W = s.sup Subtype.val := le_antisymm
    (by rw [← SetLike.coe_subset_coe, CompactOpens.coe_finsetSup]; exact hs)
    (Finset.sup_le fun i _ ↦ i.property.1)
  rw [e]
  clear hs e
  induction s using Finset.induction_on with
  | empty => exact empty
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact glue _ _ i.property.2 ih

variable [QuasiSeparatedSpace X]

/-- The part of the Mayer–Vietoris exact sequence used by comparison.
The groups are indexed by the actual lattice of compact opens. -/
structure System (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X] where
  G : ℕ → CompactOpens X → AddCommGrpCat.{v}
  res (q : ℕ) {U V : CompactOpens X} : U ≤ V → G q V →+ G q U
  refl (q : ℕ) (U : CompactOpens X) (x : G q U) : res q le_rfl x = x
  trans (q : ℕ) {U V W : CompactOpens X} (h : U ≤ V) (g : V ≤ W) (x : G q W) :
    res q h (res q g x) = res q (h.trans g) x
  bot (q : ℕ) (x : G q ⊥) : x = 0
  separated (U V : CompactOpens X) (x : G 0 (U ⊔ V)) :
    res 0 (le_sup_left : U ≤ U ⊔ V) x = 0 → res 0 (le_sup_right : V ≤ U ⊔ V) x = 0 → x = 0
  glue (q : ℕ) (U V : CompactOpens X) (x : G q U) (y : G q V) :
    res q (inf_le_left : U ⊓ V ≤ U) x = res q inf_le_right y →
    ∃ z : G q (U ⊔ V), res q le_sup_left z = x ∧ res q le_sup_right z = y
  δ (q : ℕ) (U V : CompactOpens X) : G q (U ⊓ V) →+ G (q + 1) (U ⊔ V)
  exact_inf (q : ℕ) (U V : CompactOpens X) (z : G q (U ⊓ V)) :
    δ q U V z = 0 ↔ ∃ (x : G q U) (y : G q V), res q inf_le_left x - res q inf_le_right y = z
  exact_sup (q : ℕ) (U V : CompactOpens X) (z : G (q + 1) (U ⊔ V)) :
    res (q + 1) (le_sup_left : U ≤ U ⊔ V) z = 0 →
    res (q + 1) (le_sup_right : V ≤ U ⊔ V) z = 0 → ∃ x, δ q U V x = z

/-- A comparison respecting restrictions and connecting maps. -/
structure Comparison (S : System.{u, v} X) (T : System.{u, w} X) where
  map (q : ℕ) (U : CompactOpens X) : S.G q U →+ T.G q U
  natural (q : ℕ) {U V : CompactOpens X} (h : U ≤ V) (x : S.G q V) :
    map q U (S.res q h x) = T.res q h (map q V x)
  boundary (q : ℕ) (U V : CompactOpens X) (z : S.G q (U ⊓ V)) :
    map (q + 1) (U ⊔ V) (S.δ q U V z) = T.δ q U V (map q (U ⊓ V) z)

variable {S : System.{u, v} X} {T : System.{u, w} X}

namespace Comparison

variable (f : Comparison S T)

def LocalKernel (q : ℕ) :=
  ∀ (W : CompactOpens X) (z : S.G q W), f.map q W z = 0 →
    ∀ x ∈ W, ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧ S.res q h z = 0

def LocalLift (q : ℕ) :=
  ∀ (W : CompactOpens X) (z : T.G q W), ∀ x ∈ W,
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧ ∃ y, f.map q U y = T.res q h z

/-- In the kernel, vanishing on both opens implies vanishing on the union.
For positive degree, lift primitives from the two opens in the preceding
degree, then use injectivity on their intersection. -/
theorem kernel_pair (q : ℕ)
    (prev : ∀ p, p + 1 = q → ∀ W, Function.Bijective (f.map p W))
    (U V : CompactOpens X) (z : S.G q (U ⊔ V)) (hz : f.map q (U ⊔ V) z = 0)
    (hu : S.res q (le_sup_left : U ≤ U ⊔ V) z = 0)
    (hv : S.res q (le_sup_right : V ≤ U ⊔ V) z = 0) : z = 0 := by
  cases q with
  | zero => exact S.separated U V z hu hv
  | succ p =>
    obtain ⟨x, rfl⟩ := S.exact_sup p U V z hu hv
    rw [f.boundary] at hz
    obtain ⟨a, b, h⟩ := (T.exact_inf p U V _).mp hz
    obtain ⟨a', rfl⟩ := (prev p rfl U).2 a
    obtain ⟨b', rfl⟩ := (prev p rfl V).2 b
    refine (S.exact_inf p U V x).mpr ⟨a', b', (prev p rfl _).1 ?_⟩
    rw [map_sub, f.natural, f.natural, h]

theorem injective (q : ℕ)
    (prev : ∀ p, p + 1 = q → ∀ W, Function.Bijective (f.map p W))
    (hk : f.LocalKernel q) (W : CompactOpens X) : Function.Injective (f.map q W) := by
  suffices ∀ z, f.map q W z = 0 → z = 0 from
    fun x y h ↦ sub_eq_zero.mp (this (x - y) (by rw [map_sub, h, sub_self]))
  intro z hz
  let P (U : CompactOpens X) := ∀ h : U ≤ W, S.res q h z = 0
  have hp : P W := by
    apply compact_induction W P (fun _ ↦ S.bot q _)
    · intro x hx
      obtain ⟨U, h, hxU, hu⟩ := hk W z hz x hx
      exact ⟨U, h, hxU, fun _ ↦ hu⟩
    · intro U V hu hv e
      refine f.kernel_pair q prev U V _ ?_ ?_ ?_
      · rw [f.natural, hz, map_zero]
      · rw [S.trans]; exact hu _
      · rw [S.trans]; exact hv _
  simpa only [S.refl] using hp le_rfl

/-- Given injectivity on the overlap, two lifts agree there, so can be
glued. A lift in the preceding degree corrects the residual boundary. -/
theorem lift_pair (q : ℕ)
    (prev : ∀ p, p + 1 = q → ∀ W, Function.Bijective (f.map p W))
    (U V : CompactOpens X) (inj : Function.Injective (f.map q (U ⊓ V)))
    (z : T.G q (U ⊔ V))
    (hu : ∃ a, f.map q U a = T.res q le_sup_left z)
    (hv : ∃ b, f.map q V b = T.res q le_sup_right z) :
    ∃ x, f.map q (U ⊔ V) x = z := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨x, hx, hy⟩ := S.glue q U V a b (inj (by
    rw [f.natural, f.natural, ha, hb, T.trans, T.trans]))
  have h₁ : T.res q (le_sup_left : U ≤ U ⊔ V) (z - f.map q _ x) = 0 := by
    rw [map_sub, ← f.natural, hx, ha, sub_self]
  have h₂ : T.res q (le_sup_right : V ≤ U ⊔ V) (z - f.map q _ x) = 0 := by
    rw [map_sub, ← f.natural, hy, hb, sub_self]
  cases q with
  | zero => exact ⟨x, (sub_eq_zero.mp (T.separated U V _ h₁ h₂)).symm⟩
  | succ p =>
    obtain ⟨y, h⟩ := T.exact_sup p U V _ h₁ h₂
    obtain ⟨y', rfl⟩ := (prev p rfl _).2 y
    exact ⟨S.δ p U V y' + x, by rw [map_add, f.boundary, h, sub_add_cancel]⟩

theorem surjective (q : ℕ)
    (prev : ∀ p, p + 1 = q → ∀ W, Function.Bijective (f.map p W))
    (inj : ∀ W, Function.Injective (f.map q W))
    (hl : f.LocalLift q) (W : CompactOpens X) : Function.Surjective (f.map q W) := by
  intro z
  let P (U : CompactOpens X) := ∀ h : U ≤ W, ∃ y, f.map q U y = T.res q h z
  have hp : P W := by
    apply compact_induction W P (fun _ ↦ ⟨0, (map_zero _).trans (T.bot q _).symm⟩)
    · intro x hx
      obtain ⟨U, h, hxU, hu⟩ := hl W z x hx
      exact ⟨U, h, hxU, fun _ ↦ hu⟩
    · intro U V hu hv e
      refine f.lift_pair q prev U V (inj _) _ ?_ ?_
      · rw [T.trans]; exact hu _
      · rw [T.trans]; exact hv _
  simpa only [T.refl] using hp le_rfl

/-- Comparison in every degree on every compact open. -/
theorem bijective (hk : ∀ q, f.LocalKernel q) (hl : ∀ q, f.LocalLift q) (q : ℕ) :
    ∀ W, Function.Bijective (f.map q W) := by
  suffices step : ∀ k, (∀ p, p + 1 = k → ∀ W, Function.Bijective (f.map p W)) →
      ∀ W, Function.Bijective (f.map k W) by
    induction q with
    | zero => exact step 0 (by intro p h; cases h)
    | succ p ih => exact step (p + 1) (by intro k h; cases Nat.succ.inj h; exact ih)
  intro k prev W
  have hi := f.injective k prev (hk k)
  exact ⟨hi W, f.surjective k prev hi (hl k) W⟩

end Comparison

section Sheaf

open Mayer Opposite
variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

omit [QuasiSeparatedSpace X] in
/-- Joint injectivity of the two restrictions in degree zero. -/
theorem separated (U V : Opens X) (z : F.H' 0 (U ⊔ V))
    (hu : res F 0 (le_sup_left : U ≤ U ⊔ V) z = 0)
    (hv : res F 0 (le_sup_right : V ≤ U ⊔ V) z = 0) : z = 0 := by
  let M := Opens.mayerVietorisSquare U V
  have hz : M.toBiprod F 0 z = 0 := by
    refine (M.toBiprod_apply F z).trans ?_
    change (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).inv
      (res F 0 le_sup_left z, res F 0 le_sup_right z) = 0
    rw [hu, hv]
    exact map_zero _
  have := M.shortComplex_shortExact.epi_g
  change (z : F.H' 0 M.X₄) = (0 : F.H' 0 M.X₄)
  apply (F.H'AddEquivExt 0 M.X₄).injective
  apply Ext.precomp_mk₀_injective_of_epi F M.shortComplex.g
  rw [map_zero]
  refine Eq.trans ?_ (map_zero _).symm
  refine (M.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply F z).symm.trans ?_
  erw [hz, map_zero, map_zero]
  rfl

omit [QuasiSeparatedSpace X] in
/-- Compatible classes on two opens have a common lift in every degree. -/
theorem glue (q : ℕ) (U V : Opens X) (x : F.H' q U) (y : F.H' q V)
    (h : res F q (inf_le_left : U ⊓ V ≤ U) x = res F q inf_le_right y) :
    ∃ z : F.H' q (U ⊔ V), res F q le_sup_left z = x ∧ res F q le_sup_right z = y := by
  let M := Opens.mayerVietorisSquare U V
  let e := (AddCommGrpCat.biprodIsoProd (F.H' q U) (F.H' q V)).inv
  have he := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((M.sequence_exact F q (q + 1) rfl).exact 0)
  have hxy : M.fromBiprod F q (e (x, y)) = 0 :=
    (M.fromBiprod_biprodIsoProd_inv_apply F x y).trans (sub_eq_zero.mpr h)
  obtain ⟨z, hz⟩ := (he (e (x, y))).mp hxy
  have h' : e (res F q le_sup_left z, res F q le_sup_right z) = e (x, y) :=
    (M.toBiprod_apply F z).symm.trans hz
  exact ⟨z, Prod.mk.inj ((ConcreteCategory.bijective_of_isIso e).1 h')⟩

/-- The Mayer–Vietoris system of an ordinary abelian sheaf. -/
def sheafSystem : System.{u, u} X where
  G q U := F.H' q U.toOpens
  res q {U V} h := Mayer.res F q (show U.toOpens ≤ V.toOpens from h)
  refl q U x := ConcreteCategory.congr_hom
    ((F.cohomologyPresheaf q).map_id (op U.toOpens)) x
  trans q {U V W} h g x := Mayer.res_comp F q (show U.toOpens ≤ V.toOpens from h)
    (show V.toOpens ≤ W.toOpens from g) x
  bot _ x := Mayer.bottom _ x
  separated U V := separated F U.toOpens V.toOpens
  glue q U V := glue F q U.toOpens V.toOpens
  δ q U V := Mayer.boundary F q U.toOpens V.toOpens
  exact_inf q U V := Mayer.boundary_eq_zero_iff F q U.toOpens V.toOpens
  exact_sup q U V := Mayer.exists_boundary F q U.toOpens V.toOpens

end Sheaf

/-- Positive-degree local vanishing, formulated on compact opens. -/
def LocallyZero (S : System.{u, v} X) : Prop :=
  ∀ (p : ℕ) (W : CompactOpens X) (z : S.G (p + 1) W), ∀ x ∈ W,
    ∃ (U : CompactOpens X) (h : U ≤ W), x ∈ U ∧ S.res (p + 1) h z = 0

/-- On a prespectral space the compact-open basis detects local vanishing
of positive-degree sheaf cohomology classes. -/
theorem sheaf_locallyZero [PrespectralSpace X]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    LocallyZero (sheafSystem F) := by
  intro p W z x hx
  obtain ⟨V, hv, hxv, hz⟩ := Mayer.local_zero F p (U := W.toOpens) z x hx
  obtain ⟨U, ⟨ho, hc⟩, hxU, hUV⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxv V.isOpen
  let K : CompactOpens X := ⟨⟨U, hc⟩, ho⟩
  have h : K.toOpens ≤ V := hUV
  refine ⟨K, h.trans hv, hxU, ?_⟩
  have hz' : Mayer.res F (p + 1) hv z = 0 := hz
  change Mayer.res F (p + 1) (h.trans hv) z = 0
  exact (Mayer.res_comp F (p + 1) h hv z).symm.trans
    ((congrArg (Mayer.res F (p + 1) h) hz').trans (map_zero _))

theorem Comparison.bijective_of_zero (f : Comparison S T)
    (hs : LocallyZero S) (ht : LocallyZero T)
    (hk : f.LocalKernel 0) (hl : f.LocalLift 0) (q : ℕ) (W : CompactOpens X) :
    Function.Bijective (f.map q W) := by
  refine f.bijective ?_ ?_ q W
  · rintro (_ | p)
    · exact hk
    · exact fun U z _ ↦ hs p U z
  · rintro (_ | p)
    · exact hl
    · intro U z x hx
      obtain ⟨V, h, hv, hz⟩ := ht p U z x hx
      exact ⟨V, h, hv, 0, (map_zero _).trans hz.symm⟩

/-- For comparison into ordinary sheaf cohomology on a spectral limit,
the only comparison checks are the local ones on sections. -/
theorem sheaf_bijective [PrespectralSpace X]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : Comparison S (sheafSystem F)) (hs : LocallyZero S)
    (hk : f.LocalKernel 0) (hl : f.LocalLift 0) (q : ℕ) (W : CompactOpens X) :
    Function.Bijective (f.map q W) :=
  f.bijective_of_zero hs (sheaf_locallyZero F) hk hl q W

/-- Comparison on global cohomology, using Mathlib's identification
of cohomology over the terminal open with global cohomology. -/
def globalEquiv [PrespectralSpace X] [CompactSpace X]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : Comparison S (sheafSystem F)) (hs : LocallyZero S)
    (hk : f.LocalKernel 0) (hl : f.LocalLift 0) (q : ℕ) :
    S.G q ⊤ ≃+ F.H q :=
  (AddEquiv.ofBijective (f.map q ⊤) (sheaf_bijective f hs hk hl q ⊤)).trans
    ((Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X)
      q Limits.isTerminalTop).app F).addCommGroupIsoToAddEquiv

/-- A morphism of sheaves gives a comparison on the same space. -/
def comparisonOfHom {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : F ⟶ F') : Comparison (sheafSystem F) (sheafSystem F') where
  map q U :=
    (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) q).map f).app
      (Opposite.op U.toOpens)).hom
  natural q {U V} h x := ConcreteCategory.congr_hom
    (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) q).map f).naturality
      (homOfLE (show U.toOpens ≤ V.toOpens from h)).op) x
  boundary q U V z := ConcreteCategory.congr_hom
    ((Opens.mayerVietorisSquare U.toOpens V.toOpens).δ_naturality_right F f q (q + 1) rfl) z

end ScottishThirtyNine.Continuity
end
