module

public import TauCeti.RingTheory.Huber.Pair.Invariant

/-! # Dense pullbacks on fixed subrings

Take traces of approximants to a preimage under the trace on the limit.
It is enough to have a trace-one element in the limit itself.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Orbits
open TauCeti TauCeti.Huber

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsTateRing B] (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [ContinuousConstSMul G B]

private def tr {A : Type} [CommRing A] [MulSemiringAction G A] (x : A) :
    FixedPoints.subring A G :=
  ⟨∑ g : G, g • x,fun h ↦ by
    simp only [Finset.smul_sum,←mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ g • x)⟩

omit [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [ContinuousConstSMul G B] in
/-- Over a field of characteristic zero the averaging constant is allowed
to have arbitrarily large norm. -/
theorem trace_one (hu : IsUnit (Fintype.card G : B)) :
    ∃ b : B, ∑ g : G, g • b = 1 := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  refine ⟨b,hu.mul_left_cancel ?_⟩
  have hg (g : G) : (Fintype.card G : B) * (g • b) = 1 := by
    have h := congrArg (MulSemiringAction.toRingHom G B g) hb
    rw [map_mul,map_natCast,map_one] at h
    exact h
  simp only [Finset.mul_sum,hg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    [∀ i, MulSemiringAction G (A i)] [∀ i, ContinuousConstSMul G (A i)]
    {P : ∀ i, Pair (A i)} {Q : Pair B}

/-- For equivariant maps with dense union of images, the invariant maps
also have dense union of images when the target has a trace-one element. -/
theorem dense (f : ∀ i, (P i).Hom Q)
    (he : ∀ i (g : G) a, (f i).toRingHom (g • a) = g • (f i).toRingHom a)
    (hd : Dense (⋃ i, Set.range (f i).toRingHom))
    (ht : ∃ b : B, ∑ g : G, g • b = 1) :
    Dense (⋃ i, Set.range (invariantPair.map G (f i) (he i)).toRingHom) := by
  have hc : Continuous (tr G (A := B)) :=
    (continuous_finsetSum _ fun g _ ↦ continuous_const_smul g).subtype_mk _
  obtain ⟨b,hb⟩ := ht
  have hs (x : FixedPoints.subring B G) : tr G (b*x.val) = x := by
    apply Subtype.ext
    change (∑ g : G, g • (b*x.val)) = _
    simp only [smul_mul', show ∀ g : G, g • x.val = x.val from x.property,←Finset.sum_mul,hb,one_mul]
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  obtain ⟨y,hy,h⟩ := hd.exists_mem_open (hU.preimage hc) ⟨_,Set.mem_preimage.mpr
    (show tr G (b*x.val) ∈ U by rw [hs];exact hx)⟩
  obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hy
  refine ⟨_,h,Set.mem_iUnion.mpr ⟨i,tr G a,Subtype.ext ?_⟩⟩
  rw [invariantPair.coe_map_apply]
  change (f i).toRingHom (∑ g : G, g • a) = ∑ g : G, g • ((f i).toRingHom a)
  simp only [map_sum,he]

end ScottishForty.Orbits
end
