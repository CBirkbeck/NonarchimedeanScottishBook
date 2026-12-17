module
public import LocalPerfectoid.Questions.Q25.CoverBasis
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-! # Gluing local maps on the chart overlaps of a path space -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti CategoryTheory Limits Topology TopologicalSpace PreAdicSpace
open PreAdicSpace.IsOpenImmersion

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {I : Type}

/-- Local atlas data for the path cone. Only local maps and their
uniqueness on open subspaces are required. -/
structure PathAtlas (F : X ⟶ X) (I : Type) where
  A : I → PreAdicSpace.{0}
  hs : ∀ i, isSheafy (A i)
  L : ∀ i, ℕ → (A i ⟶ X)
  hc : ∀ i n, L i (n + 1) ≫ F = L i n
  u : ∀ i, A i → Paths F.base
  hu : ∀ i, IsOpenEmbedding (u i)
  hl : ∀ i x n, (u i x).val n = (L i n).base x
  hcov : ∀ p, ∃ i x, u i x = p
  hex : ∀ i j x y, u i x = u j y → ∃ W : Opens (A i), x ∈ W ∧
    ∃ f : (A i).restrict W.isOpenEmbedding ⟶ A j,
      ∀ n, f ≫ L j n = (A i).ofRestrict W.isOpenEmbedding ≫ L i n
  huniq : ∀ i j (W : Opens (A i)) (f g : (A i).restrict W.isOpenEmbedding ⟶ A j),
    (∀ n, f ≫ L j n = (A i).ofRestrict W.isOpenEmbedding ≫ L i n) →
    (∀ n, g ≫ L j n = (A i).ofRestrict W.isOpenEmbedding ≫ L i n) → f = g

namespace PathAtlas
variable (D : PathAtlas F I) (i j : I) {W : PreAdicSpace.{0}}

/-- The overlap in the first chart. -/
def O : Opens (D.A i) := ⟨D.u i ⁻¹' Set.range (D.u j),
  (D.hu j).isOpen_range.preimage (D.hu i).continuous⟩

abbrev V := (D.A i).restrict (D.O i j).isOpenEmbedding
abbrev inc : D.V i j ⟶ D.A i := (D.A i).ofRestrict (D.O i j).isOpenEmbedding

theorem inside (z : D.V i j) : D.u i ((D.inc i j).base z) ∈ Set.range (D.u j) :=
  z.property

theorem uniq (m : W ⟶ D.A i) [IsOpenImmersion m] (f g : W ⟶ D.A j)
    (hf : ∀ n, f ≫ D.L j n = m ≫ D.L i n)
    (hg : ∀ n, g ≫ D.L j n = m ≫ D.L i n) : f = g := by
  let U : Opens (D.A i) := ⟨Set.range m.base, m.isOpenEmbedding.isOpen_range⟩
  let e := isoRestrictOfRangeEq m (O := U) rfl
  have he : e.inv ≫ m = (D.A i).ofRestrict U.isOpenEmbedding :=
    isoRestrictOfRangeEq_inv_comp m (O := U) rfl
  apply (cancel_epi e.inv).mp
  exact D.huniq i j U _ _
    (fun n ↦ by rw [Category.assoc, hf, ← Category.assoc, he])
    (fun n ↦ by rw [Category.assoc, hg, ← Category.assoc, he])

/-- Glue the local lifts over the full inverse image of the next chart.
Uniqueness is used on pullbacks of open immersions. -/
theorem other : ∃ a : D.V i j ⟶ D.A j, ∀ n, a ≫ D.L j n = D.inc i j ≫ D.L i n := by
  let V := D.V i j
  let m := D.inc i j
  have loc (x : V) : ∃ U : Opens V, x ∈ U ∧ ∃ a : V.restrict U.isOpenEmbedding ⟶ D.A j,
      ∀ n, a ≫ D.L j n = V.ofRestrict U.isOpenEmbedding ≫ m ≫ D.L i n := by
    obtain ⟨y, hy⟩ := D.inside i j x
    obtain ⟨W, hx, f, hf⟩ := D.hex i j (m.base x) y hy.symm
    let U := (Opens.map m.base).obj W
    let k := V.ofRestrict U.isOpenEmbedding
    let l := (D.A i).ofRestrict W.isOpenEmbedding
    have hh : Set.range (k ≫ m).base ⊆ Set.range l.base := by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨m.base (k.base z), z.property⟩, rfl⟩
    exact ⟨U, hx, lift l _ hh ≫ f, fun n ↦ by
      rw [Category.assoc, hf, ← Category.assoc, lift_fac, Category.assoc]⟩
  choose U hx a ha using loc
  have hU : ⨆ x, U x = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩)
  let k (x : V) := V.ofRestrict (U x).isOpenEmbedding
  have hcomp (x y : V) : pullback.fst (k x) (k y) ≫ a x = pullback.snd (k x) (k y) ≫ a y := by
    apply D.uniq i j (pullback.fst (k x) (k y) ≫ k x ≫ m)
    · intro n
      rw [Category.assoc, ha, Category.assoc, Category.assoc]
    · intro n
      rw [Category.assoc, ha, Category.assoc, Category.assoc, ← Category.assoc _ (k y),
        ← pullback.condition, Category.assoc]
  have hs : isSheafy V := isSheafy_of_isOpenImmersion (D.hs i) m
  refine ⟨glueMorphisms hs U hU a hcomp, fun n ↦ hom_ext_of_ofRestrict hs U hU ?_⟩
  intro x
  rw [ofRestrict_glueMorphisms_assoc, ha]

end PathAtlas
end ScottishTwentyFive.Eventual.Rigid
end
