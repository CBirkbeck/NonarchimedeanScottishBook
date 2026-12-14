module

public import LocalPerfectoid.Questions.Q26.TwentySixObstruction
public import LocalPerfectoid.Questions.Q26.TwentySixData
public import TauCeti.AlgebraicGeometry.AdicSpace.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Center
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

@[expose] public section

namespace ScottishTwentySix
open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

universe u
noncomputable section
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-! # Two rational opens of the spectrum of a field

Each nonempty open contains the rank-one point. The chosen prime in the
integral elements supplies a higher rank point outside the two opens.
-/

/-- The canonical rank-one point for any ring of integral elements. -/
def generic (S : Pair K) : spa S.plus :=
  ⟨(normSpaPoint K).val, by
    obtain ⟨h, h'⟩ := (mem_spa_iff _ _).mp (normSpaPoint K).property
    exact (mem_spa_iff _ _).mpr ⟨h, fun a ha =>
      h' a (S.isRingOfIntegralElements.le_powerBoundedSubring ha)⟩⟩

omit [IsUltrametricDist K] in
/-- Comparison at any valuation of a field implies comparison of the
defining rank-one norms. -/
theorem norm_le_of_spa_le {S : Subring K} (z : spa S) {a b : K}
    (h : z.val.valuation a ≤ z.val.valuation b) : ‖a‖ ≤ ‖b‖ := by
  by_contra! hlt
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hlt)
  have hn : IsTopologicallyNilpotent (b / a) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rwa [norm_div, div_lt_one (norm_pos_iff.mpr ha)])
  have hl := ((isContinuous_def _).mp ((mem_spa_iff _ _).mp z.property).1
    ).lt_one_of_isTopologicallyNilpotent hn
  have hp : 0 < z.val.valuation a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_div₀, div_lt_one₀ hp] at hl
  exact hl.not_ge h

theorem generic_mem {S : Pair K} {T : Finset K} {s : K} (z : spa S.plus)
    (hz : z ∈ spaBasicOpen S.plus T s) : generic S ∈ spaBasicOpen S.plus T s := by
  obtain ⟨-, h, hs⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hz)
  refine mem_spaBasicOpen.mpr ((mem_rationalSubset_iff _ _ _ _).mpr
    ⟨(generic S).property, fun a ha => ?_, ?_⟩)
  · exact (vle_iff_norm_le_of_mem_spa (normSpaPoint K).property _ _).mpr
      (norm_le_of_spa_le z ((valuation_le_iff _ _ _).mpr (h a ha)))
  · intro hle
    have he : s = 0 := norm_le_zero_iff.mp (by
      simpa only [norm_zero] using
        (vle_iff_norm_le_of_mem_spa (normSpaPoint K).property s 0).mp hle)
    apply hs
    rw [← valuation_le_iff, he]

theorem generic_mem_open (S : Pair K) (W : Opens ↥(spa S.plus)) (z : spa S.plus)
    (hz : z ∈ W) : generic S ∈ W := by
  obtain ⟨U, hu, hz', hle⟩ := (Opens.isBasis_iff_nbhd.mp (isBasis_spaRationalOpens S.plus)) hz
  obtain ⟨T, s, -, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hu
  exact hle (generic_mem z hz')

/-- Every nonempty open of the spectrum is irreducible. -/
theorem irreducible_of_open (S : Pair K) (W : Opens ↥(spa S.plus))
    (h : generic S ∈ W) : IrreducibleSpace W := by
  apply isIrreducible_iff_irreducibleSpace.mp
  refine ⟨⟨_, h⟩, ?_⟩
  rintro U V hU hV ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  exact ⟨generic S, h, generic_mem_open S ⟨U, hU⟩ a ha',
    generic_mem_open S ⟨V, hV⟩ b hb'⟩

omit [IsUltrametricDist K] in
theorem mem_singleton_iff (S : Subring K) (x : K) (z : spa S) :
    z ∈ spaBasicOpen S {1} x ↔ 1 ≤ z.val.valuation x := by
  rw [mem_spaBasicOpen, mem_rationalSubset_iff]
  constructor
  · intro h
    simpa using (valuation_le_iff _ _ _).mpr (h.2.1 1 (by simp))
  · intro h
    refine ⟨z.property, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      rwa [← valuation_le_iff, ha, map_one]
    · rw [← valuation_le_iff, map_zero]
      exact (zero_lt_one.trans_le h).not_ge

omit [IsUltrametricDist K] in
theorem mem_singleton_of_inv {S D : Subring K} {x : K} (hx : ‖x‖ = 1)
    (hi : x⁻¹ ∈ D) (z : spa S) (hz : z.val ∈ spa D) : z ∈ spaBasicOpen S {1} x := by
  have hp : 0 < z.val.valuation x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr
    (norm_pos_iff.mp (by rw [hx]; exact zero_lt_one)))
  have hh := valuation_le_one_of_mem_spa hz hi
  rw [map_inv₀, inv_le_one₀ hp] at hh
  exact (mem_singleton_iff _ _ _).mpr hh

namespace Data
variable (d : Data K)

/-- The complement of the centre condition |u| < 1 and |v| < 1. -/
def locus : Opens ↥(spa d.S.plus) :=
  spaBasicOpen d.S.plus {1} d.u ⊔ spaBasicOpen d.S.plus {1} d.v

theorem proper : ∃ z : spa d.S.plus, z ∉ d.locus := by
  have _ := d.isPrime
  obtain ⟨π, hπ⟩ := d.S.isRingOfIntegralElements.exists_isPseudoUniformizer
  obtain ⟨z, hz, h⟩ := exists_mem_spa_forall_valuation_lt_one_iff_mem
    d.S.isRingOfIntegralElements.isOpen hπ d.prime
    (d.small π (isPseudoUniformizer_iff_norm_lt_one.mp hπ).2)
  refine ⟨⟨z, hz⟩, ?_⟩
  rintro (hu | hv)
  · exact ((h d.u).mpr d.u_mem).not_ge ((mem_singleton_iff _ _ _).mp hu)
  · exact ((h d.v).mpr d.v_mem).not_ge ((mem_singleton_iff _ _ _).mp hv)

theorem compact : CompactSpace d.locus := by
  have hc (s : K) : IsCompact (spaBasicOpen d.S.plus {1} s : Set (spa d.S.plus)) :=
    isCompact_of_mem_spaRationalFamily (mem_spaRationalOpens.mp
      (spaBasicOpen_mem_spaRationalOpens (by simp)))
  exact isCompact_iff_compactSpace.mp ((hc d.u).union (hc d.v))

theorem irreducible : IrreducibleSpace d.locus := by
  apply irreducible_of_open
  left
  apply (mem_singleton_iff _ _ _).mpr
  rw [← map_one (generic d.S).val.valuation, valuation_le_iff]
  exact (vle_iff_norm_le_of_mem_spa (normSpaPoint K).property _ _).mpr (by
    rw [norm_one, d.norm_u])

variable [CompleteSpace K]

/-- Each ring of integral elements in a complete nonarchimedean field
gives a sheafy Huber pair. -/
theorem sheaf (S : Pair K) : IsSheafyForEveryPresentation S.plus :=
  isSheafyForEveryPresentation_of_isStronglyNoetherian S.isRingOfIntegralElements

/-- The pair of definition used to present the ambient spectrum. -/
def pod : PairOfDefinition K :=
  (exists_pairOfDefinition_ringOfDefinition_le d.S.isRingOfIntegralElements.isOpen).choose

omit [CompleteSpace K] in
theorem pod_le : d.pod.ringOfDefinition ≤ d.S.plus :=
  (exists_pairOfDefinition_ringOfDefinition_le d.S.isRingOfIntegralElements.isOpen).choose_spec

abbrev space : PreAdicSpace.{u} := (model d.pod d.S d.pod_le).restrict d.locus.isOpenEmbedding

theorem adic : PreAdicSpace.isAdic d.space :=
  PreAdicSpace.isAdic_restrict _ (isAdic_presentationLimitPreAdicSpace d.pod d.S.plus
    d.S.isRingOfIntegralElements.isPowerBounded_of_mem d.pod_le ((sheaf d.S).isSheaf d.pod d.pod_le))

theorem not_affinoid : ¬ PreAdicSpace.isAffinoid d.space := by
  have hu : d.S.plus ≤ d.U.plus := d.inter.le.trans inf_le_left
  have hv : d.S.plus ≤ d.V.plus := d.inter.le.trans inf_le_right
  refine not_affinoid_of_plus_intersection d.pod d.S d.U d.V (Pair.powerBounded K)
    d.pod_le hu hv d.inter.ge ?_ ?_ (sheaf _) (sheaf _) (sheaf _) (sheaf _)
    d.locus (fun z h => Or.inl (mem_singleton_of_inv d.norm_u d.inv_u z h))
      (fun z h => Or.inr (mem_singleton_of_inv d.norm_v d.inv_v z h)) d.proper
  · rw [Pair.powerBounded_plus]
    exact d.U.isRingOfIntegralElements.le_powerBoundedSubring
  · rw [Pair.powerBounded_plus]
    exact d.V.isRingOfIntegralElements.le_powerBoundedSubring

end Data

end
end ScottishTwentySix
