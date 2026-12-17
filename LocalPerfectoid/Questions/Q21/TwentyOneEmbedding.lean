module
public import LocalPerfectoid.Questions.Q21.TwentyOneInclusions

/-! # The tower embeddings and their integral subrings -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber UniformSpace Polynomial Topology Pointwise

section Maps
variable {R S : Type*} [CommRing R] [CommRing S] [UniformSpace R] [UniformSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S] [Nontrivial R] [Nontrivial S]

theorem coordinates_embedding (p : ℕ) (z : R) :
    IsEmbedding (AdjoinRoot.basisXPowSubC (p + 1) z).equivFun := by
  let e := (AdjoinRoot.basisXPowSubC (p + 1) z).equivFun
  exact IsEmbedding.of_leftInverse e.left_inv
    (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

theorem embedding_change (p : ℕ) (z : R) (w : S) (f : R →+* S) (h : f z = w)
    (hf : IsEmbedding f) : IsEmbedding (change p z w f h) := by
  apply IsEmbedding.of_comp (continuous_change p z w f h hf.continuous)
    (coordinates_embedding p w).continuous
  have hh : (AdjoinRoot.basisXPowSubC (p + 1) w).equivFun ∘ (change p z w f h) =
      (Pi.map (fun _ : Fin (p + 1) ↦ (f : R → S))) ∘
        (AdjoinRoot.basisXPowSubC (p + 1) z).equivFun := by
    funext x i
    exact change_coord p z w f h x i
  rw [hh]
  exact (IsEmbedding.piMap (fun _ ↦ hf)).comp (coordinates_embedding p z)

omit [Nontrivial R] [Nontrivial S] [IsTopologicalRing R] [IsTopologicalRing S] in
theorem reflects_power_bounded (f : R →+* S) (hf : IsEmbedding f) {x : R}
    (hx : IsPowerBounded (f x)) : IsPowerBounded x := by
  rw [isPowerBounded_iff, isBounded_iff] at hx ⊢
  intro U hU
  rw [hf.isInducing.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W, hW, hWV⟩ := hx V hV
  refine ⟨f ⁻¹' W, hf.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero]), ?_⟩
  rintro _ ⟨a, ha, _, ⟨n, rfl⟩, rfl⟩
  apply hVU
  change f (a * x ^ n) ∈ V
  rw [map_mul, map_pow]
  exact hWV (Set.mul_mem_mul ha (Set.mem_range_self n))

end Maps

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

theorem inclA_embedding (i : ℕ) : IsEmbedding (inclA p c i) :=
  embedding_change p _ _ _ _ IsEmbedding.subtypeVal

theorem inclA_integral (i : ℕ) (x : D p c i) :
    IsPowerBounded (inclA p c i x) ↔ IsPowerBounded x :=
  ⟨reflects_power_bounded _ (inclA_embedding p c i),
    fun h ↦ h.map_of_isTateRing (inclA_continuous p c i).continuousAt⟩

def integralMap (i : ℕ) : powerBoundedSubring (D p c i) →+* powerBoundedSubring (A p c) :=
  ((inclA p c i).comp (powerBoundedSubring (D p c i)).subtype).codRestrict _
    fun x ↦ mem_powerBoundedSubring.mpr
      ((inclA_integral p c i _).mpr (mem_powerBoundedSubring.mp x.property))

theorem dense_integral_inclA :
    Dense (⋃ i, Set.range (integralMap p c i)) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  have ho := (isOpen_powerBoundedSubring (A p c)).isOpenMap_subtypeVal _ hU
  obtain ⟨_, hi, ⟨x, hx, rfl⟩⟩ := (dense_inclA p c).exists_mem_open ho (hne.image _)
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hi
  have hy' : IsPowerBounded y := (inclA_integral p c i y).mp (by
    rw [hy]
    exact mem_powerBoundedSubring.mp x.property)
  refine ⟨x, hx, Set.mem_iUnion.mpr ⟨i, ⟨y, mem_powerBoundedSubring.mpr hy'⟩, Subtype.ext hy⟩⟩

end ScottishTwentyOne.Gauss
