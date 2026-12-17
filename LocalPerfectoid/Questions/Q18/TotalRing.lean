module

public import LocalPerfectoid.Questions.Q18.PlusTrace
public import LocalPerfectoid.Questions.Q25.VaryingCompletion
import LocalPerfectoid.Questions.Q25.VaryingPlus

/-! # A trace criterion for a prescribed total ring

The finite levels have dense image in the given Tate ring. Each compatible
path must be realized on every individual projection. Joint lifting of
paths suffices, as does surjectivity of each projection separately.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Topology UniformSpace
open ScottishTwentyFive.Eventual.Varying ScottishTwentyFive.Eventual.Rigid
open scoped Pointwise

namespace Prescribed

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)
    {B : Type} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    (D : Pair B) (u : ∀ i, (S i).Hom D)
    (hu : ∀ i j h, (u j).toRingHom.comp (σ i j h) = (u i).toRingHom)
    (hd : Dense (⋃ i, Set.range (u i).toRingHom))
    (ht : ∀ z : CompatibleFamily (transitions S σ hc hp), ∀ i,
      z.val i ∈ Set.range (u i).spaComap)

/-- Integrality of a finite representative in the canonical completion
already holds in the lattice of the uncompleted colimit. -/
theorem inclusion_integral_iff (i : ℕ) (a : A i) :
    inclusion S σ hc hp hπ i a ∈ (limitPair S σ hc hp hπ).plus ↔
      level S σ hc hp hπ i a ∈ lattice S σ hc hp hπ := by
  let L := lattice S σ hc hp hπ
  have hclosed : IsClosed (L : Set (Col S σ hc hp hπ)) :=
    L.toAddSubgroup.isClosed_of_isOpen (isIntegral S σ hc hp hπ).isOpen
  have h := (Completion.isUniformInducing_coe (Col S σ hc hp hπ)).isInducing
  have he := h.closure_eq_preimage_closure_image (L : Set (Col S σ hc hp hπ))
  rw [hclosed.closure_eq] at he
  rw [limitPair_plus, completionPlus_def]
  exact Set.ext_iff.mp he.symm _

include hu ht in
theorem integral_iff (i : ℕ) (a : A i) :
    (u i).toRingHom a ∈ D.plus ↔
      inclusion S σ hc hp hπ i a ∈ (limitPair S σ hc hp hπ).plus := by
  constructor
  · obtain ⟨e, he⟩ := comparison S σ hc hp hπ
    apply projected_plus D _ (u i) (stageHom S σ hc hp hπ i)
    rintro _ ⟨x, rfl⟩
    rw [← he]
    exact ht (e x) i
  · intro h
    have hl := (inclusion_integral_iff S σ hc hp hπ i a).mp h
    obtain ⟨j, b, hb, hj⟩ := (lattice_iff S σ hc hp hπ _).mp hl
    let g : Col S σ hc hp hπ →+* B := DirectLimit.Ring.lift A σ B
      (fun i ↦ (u i).toRingHom) fun i j h x ↦ DFunLike.congr_fun (hu i j h) x
    have he : (u j).toRingHom b = (u i).toRingHom a := congrArg g hj
    rw [← he]
    exact (u j).map_mem_plus b hb

include hu hd ht in
/-- The plus ring of the given total pair is determined by the family
of integral images, before assuming that this family is bounded. -/
theorem closure_integral :
    closure (⋃ i, (u i).toRingHom '' ((S i).plus : Set (A i))) = (D.plus : Set B) := by
  refine le_antisymm (closure_minimal ?_
    (D.plus.toAddSubgroup.isClosed_of_isOpen D.isRingOfIntegralElements.isOpen)) ?_
  · intro y hy
    obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.mp hy
    exact (u i).map_mem_plus a ha
  · intro y hy
    refine mem_closure_iff.mpr fun U hU hyU ↦ ?_
    obtain ⟨_, ha, hV, hb⟩ := hd.exists_mem_open (hU.inter D.isRingOfIntegralElements.isOpen)
      ⟨y, hyU, hy⟩
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A 0)
    have hl := (inclusion_integral_iff S σ hc hp hw i a).mp
      ((integral_iff S σ hc hp hw D u hu ht i a).mp hb)
    obtain ⟨j, b, hb', hj⟩ := (lattice_iff S σ hc hp hw _).mp hl
    let g : Col S σ hc hp hw →+* B := DirectLimit.Ring.lift A σ B
      (fun i ↦ (u i).toRingHom) fun i j h x ↦ DFunLike.congr_fun (hu i j h) x
    exact ⟨_, hV, Set.mem_iUnion.mpr ⟨j, b, hb', congrArg g hj⟩⟩

include hu hd ht in
theorem uniform_iff_bounded :
    IsUniform B ↔ IsBounded (⋃ i, (u i).toRingHom '' ((S i).plus : Set (A i))) := by
  constructor
  · intro _
    refine IsUniform.isBounded_powerBoundedSubring.subset ?_
    intro y hy
    obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.mp hy
    exact D.isRingOfIntegralElements.le_powerBoundedSubring ((u i).map_mem_plus a ha)
  · intro hb
    have h : IsBounded (D.plus : Set B) := by
      rw [← closure_integral S σ hc hp D u hu hd ht]
      exact hb.closure
    obtain ⟨v, hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
    apply isUniform_iff.mpr
    refine ((isBounded_singleton (↑hv.isUnit.unit⁻¹ : B)).mul h).subset ?_
    intro x hx
    have hn : IsTopologicallyNilpotent (v * x) := by
      rw [mul_comm]
      exact IsPowerBounded.isTopologicallyNilpotent_mul hx hv.isTopologicallyNilpotent
    exact ⟨_, rfl, _, D.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hn,
      hv.isUnit.unit.inv_mul_cancel_left x⟩

variable [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]

include hu hd ht in
/-- Under the single boundedness condition the prescribed total pair is
canonically isomorphic to the completed tower, preserving the plus rings. -/
theorem comparison_equiv
    (hb : IsBounded (⋃ i, (u i).toRingHom '' ((S i).plus : Set (A i)))) :
    ∃ e : B ≃+* Limit S σ hc hp hπ, Continuous e ∧ Continuous e.symm ∧
      (∀ i a, e ((u i).toRingHom a) = inclusion S σ hc hp hπ i a) ∧
      ∀ b, b ∈ D.plus ↔ e b ∈ (limitPair S σ hc hp hπ).plus := by
  have : IsUniform B := (uniform_iff_bounded S σ hc hp D u hu hd ht).mpr hb
  let P := limitPair S σ hc hp hπ
  obtain ⟨e, he, he', heq⟩ := varying_equiv D P σ (fun i ↦ (u i).toRingHom)
    (inclusion S σ hc hp hπ) hu (compatible S σ hc hp hπ)
    (u 0).continuous_toRingHom (stageHom S σ hc hp hπ 0).continuous_toRingHom
    hd (dense S σ hc hp hπ) (integral_iff S σ hc hp hπ D u hu ht)
  refine ⟨e, he, he', heq, ?_⟩
  have hD : IsClosed (D.plus : Set B) :=
    D.plus.toAddSubgroup.isClosed_of_isOpen D.isRingOfIntegralElements.isOpen
  have hP : IsClosed (P.plus : Set (Limit S σ hc hp hπ)) :=
    P.plus.toAddSubgroup.isClosed_of_isOpen P.isRingOfIntegralElements.isOpen
  have hh (i : ℕ) (a : A i) : (u i).toRingHom a ∈ D.plus ↔ e ((u i).toRingHom a) ∈ P.plus := by
    rw [heq]
    exact integral_iff S σ hc hp hπ D u hu ht i a
  intro b
  constructor
  · intro h
    by_contra hn
    obtain ⟨_, ha, hb', hx⟩ := hd.exists_mem_open (D.isRingOfIntegralElements.isOpen.inter
      (hP.isOpen_compl.preimage he)) ⟨b, h, hn⟩
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp ha
    exact hx ((hh i a).mp hb')
  · intro h
    by_contra hn
    obtain ⟨_, ha, hb', hx⟩ := hd.exists_mem_open (hD.isOpen_compl.inter
      (P.isRingOfIntegralElements.isOpen.preimage he)) ⟨b, hn, h⟩
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp ha
    exact hb' ((hh i a).mpr hx)

end Prescribed

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {B : Type} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    (D : Pair B) (u : ∀ i, (S i).Hom D)
    (hu : ∀ i j h, (u j).toRingHom.comp (σ i j h) = (u i).toRingHom)
    (hd : Dense (⋃ i, Set.range (u i).toRingHom))
    (ht : ∀ z : CompatibleFamily (transitions S σ hc hp), ∀ i,
      z.val i ∈ Set.range (u i).spaComap)

include hu hd ht in
/-- Perfectoidness of a prescribed total ring can be detected by a trace
test on the original levels and a common bound on their integral images.
No uniformity or embedding assumptions are made. -/
theorem perfectoid_iff_prescribed (p : ℕ) [Fact p.Prime] :
    IsPerfectoidTateRing p B ↔ TraceCriterion p A σ ∧
      IsBounded (⋃ i, (u i).toRingHom '' ((S i).plus : Set (A i))) := by
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A 0)
  rw [← perfectoid_iff_original S σ hc hp hw p]
  constructor
  · intro _
    have hb := (Prescribed.uniform_iff_bounded S σ hc hp D u hu hd ht).mp
      (IsPerfectoidTateRing.isUniform p)
    obtain ⟨e, he, he', -⟩ := Prescribed.comparison_equiv S σ hc hp hw D u hu hd ht hb
    exact ⟨IsPerfectoidTateRing.of_ringEquiv e he he', hb⟩
  · rintro ⟨_, hb⟩
    obtain ⟨e, he, he', -⟩ := Prescribed.comparison_equiv S σ hc hp hw D u hu hd ht hb
    exact IsPerfectoidTateRing.of_ringEquiv e.symm he' he

include hu hd ht in
/-- Equivalent formulation using only the prescribed plus rings. -/
theorem perfectoid_iff_prescribed_plus (p : ℕ) [Fact p.Prime] :
    IsPerfectoidTateRing p B ↔ PlusTraceCriterion p S σ ∧
      IsBounded (⋃ i, (u i).toRingHom '' ((S i).plus : Set (A i))) := by
  rw [plus_trace_iff_trace S σ hc hp p]
  exact perfectoid_iff_prescribed S σ hc hp D u hu hd ht p

end ScottishEighteen
end
