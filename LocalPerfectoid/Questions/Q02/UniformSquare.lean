module

public import LocalPerfectoid.Questions.Q02.SeriesExact
public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.RingTheory.Huber.Prod
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.FirstCountable
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition

/-!
# Topology and uniformity on the equaliser after a graph step

Once the graph ideals are closed and the difference square is exact,
the open mapping theorem makes the equaliser identification topological.
Uniformity descends through this embedding. The argument also applies to
quotients for which the induced maps to the overlap have nontrivial kernels.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph.Square

open TauCeti.Huber Filter Topology TopologicalSpace
open scoped Pointwise Uniformity

section Topology
variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [(𝓝 (0:A)).IsCountablyGenerated]
  [TopologicalSpace B] [IsTopologicalRing B] [IsCompletelyMetrizableSpace B]
  [TopologicalSpace C] [IsTopologicalRing C] [IsCompletelyMetrizableSpace C]
  [TopologicalSpace D] [T2Space D]
  {S : Square A B C D}

/-- Strictness follows from the closed range, using the global ring
itself as the ring of scalars. -/
theorem Exact.embedding (H : S.Exact) (hl : Continuous S.l) (hr : Continuous S.r)
    (hf : Continuous S.f) (hg : Continuous S.g) :
    IsEmbedding (fun a => (S.l a, S.r a)) := by
  let j := S.l.prod S.r
  have hj : Continuous j := hl.prodMk hr
  let := j.toAlgebra
  let : ContinuousConstSMul A (B × C) :=
    ⟨fun a => (continuous_const (y := j a)).mul continuous_id⟩
  let L : A →ₗ[A] B × C := Algebra.linearMap A (B × C)
  have hker : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact H.separated a (congrArg Prod.fst ha) (congrArg Prod.snd ha)
  have hrange : (L.range : Set (B × C)) = {x | S.f x.1 = S.g x.2} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact S.comm a
    · intro h
      obtain ⟨a, ha, ha'⟩ := H.glue x.1 x.2 h
      exact ⟨a, Prod.ext ha ha'⟩
  have closed : IsClosed (L.range : Set (B × C)) := by
    rw [hrange]
    exact isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)
  exact isEmbedding_iff_isStrictMap_injective.mpr
    ⟨L.isStrictMap_of_isClosed_range_of_isTateRing hj.continuousAt closed, hker⟩

/-- Power-bounded elements restrict to a bounded set on the two charts. -/
theorem Exact.uniform (H : S.Exact) (hl : Continuous S.l) (hr : Continuous S.r)
    (hf : Continuous S.f) (hg : Continuous S.g) [IsUniform B] [IsUniform C] :
    IsUniform A := by
  let j := S.l.prod S.r
  have hj : Continuous j := hl.prodMk hr
  have hi : IsInducing j := (H.embedding hl hr hf hg).isInducing
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  refine isUniform_iff.mpr (isBounded_iff.mpr ?_)
  intro U hU
  rw [hi.nhds_eq_comap, map_zero] at hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
  obtain ⟨V, hV, hVW⟩ := isBounded_iff.mp
    (isUniform_iff.mp (inferInstance : IsUniform (B × C))) W hW
  refine ⟨j ⁻¹' V, hj.continuousAt.preimage_mem_nhds (by rwa [map_zero]), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  apply hWU
  rw [Set.mem_preimage, map_mul]
  exact hVW (Set.mul_mem_mul hx (IsPowerBounded.map_of_isPseudoUniformizer hπ
    hj.continuousAt hy))

end Topology

section GraphStep

theorem continuous_reduce {R T : Type*} [CommRing R] [CommRing T]
    [TopologicalSpace R] [TopologicalSpace T] [IsTopologicalRing R] [IsTopologicalRing T]
    {φ : R →+* T} (hφ : Continuous φ) {a : R} {b : T} (h : φ a = b) :
    Continuous (reduce φ h) := by
  have hq : IsQuotientMap (Ideal.Quotient.mk (Ideal.span {a})) := isQuotientMap_quot_mk
  apply hq.continuous_iff.mpr
  exact (show Continuous (Ideal.Quotient.mk (Ideal.span {b})) from continuous_quot_mk).comp hφ

variable {A B C D : Type*} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  {S : Square A B C D}

omit [CompleteSpace A] [CompleteSpace B] [IsTateRing A] [IsTateRing B] in
theorem continuous_extend {φ : A →+* B} (hc : Continuous φ) : Continuous (extend hc) :=
  continuous_weightedMap hc _ _ _

private theorem quotient_metrizable (a : Restricted A)
    (ha : IsClosed (Ideal.span {a} : Set (Restricted A))) :
    IsCompletelyMetrizableSpace (Mod a) := by
  have _ : FirstCountableTopology (Mod a) := inferInstance
  let _ : UniformSpace (Mod a) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (Mod a) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (Mod a) := QuotientAddGroup.completeSpace_right _ _
  have _ : T2Space (Mod a) := inferInstance
  have _ : (𝓤 (Mod a)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

/-- One Laurent step preserves uniformity when the two local graph
quotients are uniform. The overlap is used for exactness and closedness,
not for a uniformity assumption on its quotient. -/
theorem Strict.uniform_graph (H : S.Strict)
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (hC : IsPowMul (norm : C → ℝ)) (hD : IsPowMul (norm : D → ℝ))
    (t s : A) (h : t = 1 ∨ s = 1)
    (hU : IsUniform (Mod (relation (S.l t) (S.l s))))
    (hV : IsUniform (Mod (relation (S.r t) (S.r s)))) :
    IsUniform (Mod (relation t s)) := by
  obtain ⟨ha, hb, hc, hd⟩ := H.closed_ideals hA hB hC hD t s h
  let a := relation t s
  let b := H.adjoin.l a
  let c := H.adjoin.r a
  let d := H.adjoin.f b
  have _ : IsTateRing (Mod a) := IsTateRing.quotient (Ideal.span {a})
  have _ : IsTopologicalRing (Mod a) := inferInstance
  have _ : FirstCountableTopology (Mod a) := inferInstance
  let _ : UniformSpace (Mod a) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (Mod a) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (Mod a) := QuotientAddGroup.completeSpace_right _ _
  have _ : IsCompletelyMetrizableSpace (Mod b) := quotient_metrizable b hb
  have _ : IsCompletelyMetrizableSpace (Mod c) := quotient_metrizable c hc
  have _ : IsCompletelyMetrizableSpace (Mod d) := quotient_metrizable d hd
  have _ : IsUniform (Mod b) := by
    change IsUniform (Mod (extend H.cl (relation t s)))
    rwa [extend_relation]
  have _ : IsUniform (Mod c) := by
    change IsUniform (Mod (extend H.cr (relation t s)))
    rwa [extend_relation]
  exact (H.exact_graph (fun x => hD x (by decide)) t s h).uniform
    (continuous_reduce (continuous_extend H.cl) rfl)
    (continuous_reduce (continuous_extend H.cr) rfl)
    (continuous_reduce (continuous_extend H.cf) rfl)
    (continuous_reduce (continuous_extend H.cg) (H.adjoin.comm a).symm)

end GraphStep
end ScottishBook.Question02.Graph.Square
end
end
