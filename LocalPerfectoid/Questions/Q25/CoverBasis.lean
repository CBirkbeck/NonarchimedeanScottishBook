module
public import LocalPerfectoid.Questions.Q25.Nest

/-! # Tilde-limit density and arbitrary perfectoid charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

variable {X Y Z : PreAdicSpace.{0}}

include hS in
private theorem refine_lift (j : Z ⟶ aff S Q hQ) [IsOpenImmersion j] (y : Z) :
    ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (l : aff R W hW ⟶ Z),
      IsOpenImmersion l ∧ y ∈ Set.range l.base ∧
      (∀ (p : ℕ) [Fact p.Prime], IsPerfectoidTateRing p B → IsPerfectoidTateRing p C) ∧
      FractionDense (l ≫ j) := by
  let O : Opens (spa S.plus) := ⟨Set.range j.base, j.isOpenEmbedding.isOpenMap.isOpen_range⟩
  obtain ⟨C, _, _, _, _, _, _, _, R, hR, W, hW, v, hv, ⟨x, hx⟩, hO, hp, hf⟩ :=
    refine_top S hS Q hQ (j.base y) O (Set.mem_range_self _)
  let l := IsOpenImmersion.lift j v hO
  have hl : l ≫ j = v := IsOpenImmersion.lift_fac _ _ _
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, R, hR, W, hW, l, IsOpenImmersion.isOpenImmersion_lift j v hO,
    ⟨x, ?_⟩, hp, ?_⟩
  · exact j.isOpenEmbedding.injective ((congrArg (fun g ↦ g.base x) hl).trans hx)
  · rw [hl]
    exact hf

variable {F : X ⟶ X} (T : PathCone F Y) (p : ℕ) [Fact p.Prime]

/-- Arbitrary complete sheafy analytic affinoid charts with tilde-limit
density. No uniformity condition is imposed on these charts. -/
def TildeCover : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Dense (T.images w)

/-- A neighbourhood basis of perfectoid affinoids satisfying tilde-limit
density on each member. -/
def PerfectBasis : Prop :=
  ∀ y : Y, ∀ O : Opens Y, y ∈ O →
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsPerfectoidTateRing p B) (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧
      Set.range w.base ⊆ (O : Set Y) ∧ Dense (T.images w)

/-- For an arbitrary ambient adic system, density on an unrelated complete
sheafy chart cover transfers to a basis of perfectoid charts. -/
theorem perfect_basis (hX : isSheafy X) (hY : IsPerfectoidSpace p Y)
    (h : TildeCover T) : PerfectBasis T p := by
  intro y O hy
  obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, ⟨b, hb⟩, hd⟩ := h y
  obtain ⟨U, hU, hy'⟩ := hY.2.2 y
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, hR, W, hW, ⟨φ⟩⟩ := (mem_propOpens_iff _).mp hU
  let v := φ.inv ≫ Y.ofRestrict U.isOpenEmbedding
  let z : spa R.plus := φ.hom.base ⟨y, hy'⟩
  have hz : v.base z = y := by
    let a : Y.restrict U.isOpenEmbedding := ⟨y, hy'⟩
    exact congrArg (fun f ↦ (Y.ofRestrict U.isOpenEmbedding).base (f.base a)) φ.hom_inv_id
  let M : Opens Y := ⟨Set.range w.base, w.isOpenEmbedding.isOpenMap.isOpen_range⟩
  let V := (Opens.map v.base).obj (M ⊓ O)
  have hz' : z ∈ V := show v.base z ∈ M ⊓ O from hz.symm ▸ (show y ∈ M ⊓ O from ⟨⟨b, hb⟩, hy⟩)
  obtain ⟨D, _, _, _, _, _, _, _, P, hP, N, hN, u, hu, ⟨d, hd'⟩, ho, hD, _⟩ :=
    refine_top R hR W hW z V hz'
  have hD' : IsPerfectoidTateRing p D := hD p hC
  have hs : Set.range (u ≫ v).base ⊆ Set.range w.base := by
    rintro _ ⟨a, rfl⟩
    exact (ho (Set.mem_range_self a)).1
  let j := IsOpenImmersion.lift w (u ≫ v) hs
  have hj : j ≫ w = u ≫ v := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨E, _, _, _, _, _, _, _, L, hL, A, hA, k, hk, ⟨e, he⟩, _, hf⟩ := refine_lift S hS Q hQ j d
  obtain ⟨G, _, _, _, _, _, _, _, J, hJ, I, hI, l, hl, ⟨x, hx⟩, hG, hg⟩ := refine_lift P hP N hN k e
  have hp : IsPerfectoidTateRing p G := hG p hD'
  have := IsPerfectoidTateRing.isUniform p (R := G)
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hp, J, hJ, I, hI, l ≫ k ≫ j ≫ w, inferInstance, ⟨x, ?_⟩, ?_,
    nested_dense T J I hI hX w j k l hd hf hg⟩
  · rw [hj, comp_base_apply, comp_base_apply, comp_base_apply, hx, he, hd', hz]
  · rw [hj]
    rintro _ ⟨a, rfl⟩
    exact (ho (Set.mem_range_self ((l ≫ k).base a))).2

omit [Fact p.Prime] in
theorem PerfectBasis.cover (h : PerfectBasis T p) : PerfectCover T p := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hs, Q, hQ, w, hw, hy, _, hd⟩ := h y ⊤ (Opens.mem_top _)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hp, S, hs, Q, hQ, w, hw, hy, hd⟩

omit [Fact p.Prime] in
theorem PerfectCover.tilde (h : PerfectCover T p) : TildeCover T := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hs, Q, hQ, w, hw, hy, hd⟩ := h y
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S, hs, Q, hQ, w, hw, hy, hd⟩

theorem perfect_cover_iff (hX : isSheafy X) (hY : isSheafy Y) :
    PerfectCover T p ↔ TildeCover T ∧ IsPerfectoidSpace p Y :=
  ⟨fun h ↦ ⟨PerfectCover.tilde T p h, PerfectCover.space T p hY h⟩,
   fun h ↦ PerfectBasis.cover T p (perfect_basis T p hX h.2 h.1)⟩

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K]

/-- Every finite return map must pass its bounded test. No cover by return
domains or uniformity of the chosen dense charts is needed. -/
theorem tilde_necessary (r : ReturnChart F K) (hX : isSheafy X)
    (hY : IsPerfectoidSpace p Y) (h : TildeCover T) :
    r.test p ∧ IsPerfectoidAffinoid p (r.space T) ∧
      Dense (⋃ i, Set.range (scalars _ _ _ _ (r.cone T) i)) := by
  have hc := PerfectBasis.cover T p (perfect_basis T p hX hY h)
  have ha := UniformBasis.approx T r (StableCover.basis T hX (PerfectCover.stable T p hc))
  exact ⟨r.necessary p T ha hY, r.global_of_perfectoid p T ha hY⟩

theorem tilde_space_iff {I : Type*} (R : I → ReturnChart F K)
    (hX : isSheafy X) (hY : isSheafy Y) (h : TildeCover T)
    (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base) :
    IsPerfectoidSpace p Y ↔ StableCover T ∧ ∀ i, (R i).test p :=
  (show IsPerfectoidSpace p Y ↔ TildeCover T ∧ IsPerfectoidSpace p Y from
    ⟨fun hy ↦ ⟨h, hy⟩, And.right⟩).trans
    ((perfect_cover_iff T p hX hY).symm.trans (tilde_cover_iff T p R hX hY hR))

end ScottishTwentyFive.Eventual.Rigid
end
