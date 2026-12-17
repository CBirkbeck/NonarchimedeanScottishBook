module
public import LocalPerfectoid.Questions.Q25.ReturnCriterion

/-! # Periodic completely invariant open covers of nonaffinoid dynamics -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26

variable {X Y : PreAdicSpace.{0}}

theorem aff_cont {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] (hA : IsAffinoidAlgebra K A) (g : A →ₐ[K] A) :
    Continuous g.toRingHom := by
  have := hA.isNoetherianRing
  exact hA.continuous_algHom g

/-- A strict affinoid open preserved in both directions by some positive
iterate, with finite return map. The ambient space need not be affinoid. -/
structure ReturnChart (F : X ⟶ X) (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] where
  A : Type
  [ring : NormedCommRing A]
  [alg : NormedAlgebra K A]
  [ultra : IsUltrametricDist A]
  [complete : CompleteSpace A]
  [nontrivial : Nontrivial A]
  [tate : IsTateRing A]
  aff : IsAffinoidAlgebra K A
  P : PairOfDefinition A
  sheafy : IsSheafyForEveryPresentation (powerBoundedSubring A)
  σ : A →ₐ[K] A
  finite : σ.Finite
  m : ℕ
  pos : 0 < m
  j : chart P ⟶ X
  [imm : IsOpenImmersion j]
  compat : j ≫ iterateMap F m =
    dynamics P sheafy σ.toRingHom (aff_cont aff σ) ≫ j
  back : ∀ x, (iterateMap F m).base x ∈ Set.range j.base → x ∈ Set.range j.base

attribute [instance] ReturnChart.ring ReturnChart.alg ReturnChart.ultra ReturnChart.complete
  ReturnChart.nontrivial ReturnChart.tate ReturnChart.imm

variable {F : X ⟶ X} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (r : ReturnChart F K) (T : PathCone F Y)

namespace ReturnChart

abbrev space := Y.restrict (T.above r.j).isOpenEmbedding

def cone : PathCone (dynamics r.P r.sheafy r.σ.toRingHom (aff_cont r.aff r.σ))
    (r.space T) :=
  (T.restrict_return r.j r.m r.pos r.compat r.back).choose

theorem cone_level (i : ℕ) : (r.cone T).level i ≫ r.j =
    Y.ofRestrict (T.above r.j).isOpenEmbedding ≫ T.level (r.m * i) :=
  (T.restrict_return r.j r.m r.pos r.compat r.back).choose_spec i

abbrev approx := Approximable _ _ _ _ (r.cone T)

abbrev densePerfect (p : ℕ) := DensePerfectCharts _ _ _ _ (r.cone T) p

abbrev test (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] := Condition r.aff r.σ p

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

theorem criterion (hY : isSheafy Y) :
    r.densePerfect T p ↔ r.approx T ∧ r.test p :=
  finite_return_iff _ _ p r.aff r.σ r.finite _ (r.cone T) (isSheafy_restrict _ hY)

theorem affinoid (hY : isSheafy Y) (ha : r.approx T) (ht : r.test p) :
    IsPerfectoidAffinoid p (r.space T) ∧
    Dense (⋃ i, Set.range (scalars _ _ _ _ (r.cone T) i)) :=
  finite_return _ _ p r.aff r.σ r.finite _ (r.cone T) (isSheafy_restrict _ hY) ha ht

end ReturnChart

variable {I : Type*} (R : I → ReturnChart F K) (p : ℕ) [Fact p.Prime]
    [IsPerfectoidField p K]

/-- Each chart uses its own period, degree, reduction and iteration bound. -/
theorem periodic_iff (hY : isSheafy Y) :
    (∀ i, (R i).densePerfect T p) ↔ (∀ i, (R i).approx T) ∧ ∀ i, (R i).test p := by
  simp only [ReturnChart.criterion _ T p hY, forall_and]

/-- A covering family of successful return charts gives a perfectoid space,
with the inverse image of each chart affinoid perfectoid. -/
theorem periodic (hY : isSheafy Y) (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base)
    (ha : ∀ i, (R i).approx T) (ht : ∀ i, (R i).test p) :
    IsPerfectoidSpace p Y ∧ ∀ i, IsPerfectoidAffinoid p ((R i).space T) := by
  have h (i : I) := ((R i).affinoid T p hY (ha i) (ht i)).1
  have h' (y : Y) : ∃ U ∈ Y.propOpens (IsPerfectoidAffinoid p), y ∈ U := by
    obtain ⟨i, hi⟩ := hR ((T.level 0).base y)
    exact ⟨T.above (R i).j, (mem_propOpens_iff _).mpr (h i), hi⟩
  refine ⟨⟨Fact.out, isAdic_iff.mpr ⟨hY, ?_⟩, h'⟩, h⟩
  refine isLocallyAffinoid_of_jointly_surjective
    (fun i ↦ Y.ofRestrict (T.above (R i).j).isOpenEmbedding) ?_ ?_
  · intro i
    obtain ⟨B, _, _, _, _, _, _, _, _, S, _, Q, hQ, e⟩ := h i
    exact isLocallyAffinoid_of_isAffinoid ((isAffinoid_iff _).mpr ⟨B, _, _, _, _, S, Q, hQ, e⟩)
  · intro y
    obtain ⟨i, hi⟩ := hR ((T.level 0).base y)
    exact ⟨i, ⟨y, hi⟩, rfl⟩

end ScottishTwentyFive.Eventual.Rigid
end
