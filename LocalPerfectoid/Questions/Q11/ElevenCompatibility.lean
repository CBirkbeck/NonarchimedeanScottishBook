module

public import LocalPerfectoid.Questions.Q11.ElevenBaseChange

@[expose] public section

/-!
# Problem 11. Compatibility of extension maps with restrictions

For any inclusion of Laurent charts which survives scalar extension, the two
restriction maps commute with extension of scalars. This applies to both
restrictions to every overlap in the atlas.
-/

open TauCeti

namespace ScottishEleven.Chart

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
private theorem quotient_t2 (hA : IsAffinoidAlgebra K A) (I : Ideal A) : T2Space (A ⧸ I) := by
  have := hA.isClosed_ideal I
  exact inferInstance
private theorem quotient_continuous (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (I : Ideal A) (J : Ideal B)
    (f : A ⧸ I →ₐ[K] B ⧸ J) : Continuous f := by
  have := hA.isNoetherianRing
  have := hB.isClosed_ideal J
  exact continuous_coinduced_dom.mpr ((hB.quotient J).continuous_algHom (f.comp (Ideal.Quotient.mkₐ K I)))
variable {d : ℕ} (C D : Chart K d)
theorem t2 : T2Space C.Ring :=
  quotient_t2 (K := K) ((isAffinoidAlgebra_tate (K := K) (σ := Fin d)).isRestricted_subring
    (τ := Fin (C.r + C.s))) (laurentFractionIdeal C.f C.g)
theorem restriction_continuous (f : C.Ring →ₐ[K] D.Ring) : Continuous f :=
  quotient_continuous (K := K) ((isAffinoidAlgebra_tate (K := K) (σ := Fin d)).isRestricted_subring
    (τ := Fin (C.r + C.s))) ((isAffinoidAlgebra_tate (K := K) (σ := Fin d)).isRestricted_subring
    (τ := Fin (D.r + D.s))) (laurentFractionIdeal C.f C.g) (laurentFractionIdeal D.f D.g) f

omit [CompleteSpace K] in
/-- A continuous homomorphism from a Laurent chart is determined by its
restriction to the ambient polydisc, even with a change of ground field. -/
theorem hom_ext {T : Type u} [CommRing T] [TopologicalSpace T] [T2Space T]
    {α β : C.Ring →+* T} (ha : Continuous α) (hb : Continuous β)
    (h : ∀ z, α (C.inclusion z) = β (C.inclusion z)) : α = β := by
  refine Ideal.Quotient.ringHom_ext
    (TauCeti.MvPowerSeries.isRestricted_subring_ringHom_ext_of_continuous
      (ha.comp continuous_quotient_mk') (hb.comp continuous_quotient_mk') ?_ ?_)
  · intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.mk_algebraMap]
    exact h a
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [RingHom.comp_apply,RingHom.comp_apply,LaurentFraction.mk_X_castAdd]
      exact h _
    · rw [RingHom.comp_apply,RingHom.comp_apply,LaurentFraction.mk_X_natAdd]
      have hu := LaurentFraction.isUnit_algebraMap (f := C.f) (g := C.g) j
      rw [hu.map_ringInverse,hu.map_ringInverse]
      exact congrArg Ring.inverse (h _)

variable (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L]

omit [CompleteSpace K] [CompleteSpace L] in
noncomputable def extend : C.Ring →+* (C.baseChange L).Ring :=
  (C.baseChange_chart L).choose

omit [CompleteSpace K] [CompleteSpace L] in
theorem extend_isBaseChange : IsBaseChange K L (C.extend L) :=
  (C.baseChange_chart L).choose_spec.1

omit [CompleteSpace K] [CompleteSpace L] in
theorem extend_inclusion (a : Disc K d) :
    C.extend L (C.inclusion a) = (C.baseChange L).inclusion (coeffMap L a) :=
  (C.baseChange_chart L).choose_spec.2 a

/-- Every restriction map over the polydisc commutes with scalar extension. -/
theorem extend_natural (φ : C.Ring →ₐ[K] D.Ring)
    (ψ : (C.baseChange L).Ring →ₐ[L] (D.baseChange L).Ring)
    (hφ : φ.comp C.inclusion = D.inclusion)
    (hψ : ψ.comp (C.baseChange L).inclusion = (D.baseChange L).inclusion) :
    (D.extend L).comp φ.toRingHom = ψ.toRingHom.comp (C.extend L) := by
  have := (D.baseChange L).t2
  refine C.hom_ext ((D.extend_isBaseChange L).continuous.comp (C.restriction_continuous D φ))
    (((C.baseChange L).restriction_continuous _ ψ).comp (C.extend_isBaseChange L).continuous) ?_
  intro a
  change D.extend L ((φ.comp C.inclusion) a) =
    ψ (C.extend L (C.inclusion a))
  rw [hφ,D.extend_inclusion,C.extend_inclusion]
  exact (AlgHom.congr_fun hψ _).symm


/-- The restriction maps on an overlap can be chosen simultaneously
over both fields and give a commutative square in the coordinate rings. -/
theorem extend_restriction (h : D.points ⊆ C.points)
    (h' : (D.baseChange L).points ⊆ (C.baseChange L).points) :
    ∃ (φ : C.Ring →ₐ[K] D.Ring)
      (ψ : (C.baseChange L).Ring →ₐ[L] (D.baseChange L).Ring),
      φ.comp C.inclusion = D.inclusion ∧
      ψ.comp (C.baseChange L).inclusion = (D.baseChange L).inclusion ∧
      (D.extend L).comp φ.toRingHom = ψ.toRingHom.comp (C.extend L) := by
  obtain ⟨φ,hφ,-⟩ := C.subdomain.existsUnique_algHom D.subdomain.isAffinoidAlgebra
    D.inclusion (D.subdomain.range_maximalSpectrumComap_subset.trans h)
  obtain ⟨ψ,hψ,-⟩ := (C.baseChange L).subdomain.existsUnique_algHom
    (D.baseChange L).subdomain.isAffinoidAlgebra (D.baseChange L).inclusion
    ((D.baseChange L).subdomain.range_maximalSpectrumComap_subset.trans h')
  exact ⟨φ,ψ,hφ,hψ,C.extend_natural D L φ ψ hφ hψ⟩

def Compatible (C D : Chart K d) (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] : Prop :=
  ∃ (φ : C.Ring →ₐ[K] D.Ring)
    (ψ : (C.baseChange L).Ring →ₐ[L] (D.baseChange L).Ring),
    φ.comp C.inclusion = D.inclusion ∧
    ψ.comp (C.baseChange L).inclusion = (D.baseChange L).inclusion ∧
    (D.extend L).comp φ.toRingHom = ψ.toRingHom.comp (C.extend L)

/-- Both restriction maps commute with scalar extension. -/
theorem compatible_overlap :
    C.Compatible (C.inter D) L ∧ D.Compatible (C.inter D) L := by
  constructor
  · apply C.extend_restriction
    · rw [points_inter]
      exact Set.inter_subset_left
    rw [baseChange_inter,points_inter]
    exact Set.inter_subset_left
  · apply D.extend_restriction
    · rw [points_inter]
      exact Set.inter_subset_right
    rw [baseChange_inter,points_inter]
    exact Set.inter_subset_right

end ScottishEleven.Chart
