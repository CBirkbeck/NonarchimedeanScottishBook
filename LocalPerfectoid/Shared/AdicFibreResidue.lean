module

public import LocalPerfectoid.Shared.Fibres
public import TauCeti.RingTheory.Huber.ValuedField
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion

/-!
# Completed point residue fields at all ranks

A continuous ring homomorphism from a valued Tate field into a nonzero separated Huber
ring is a uniform embedding. Apply this to Frobenius on a complete field to see that
its range is closed. This avoids choosing a rank-one coarsening or a real norm.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Topology Filter Pointwise

section Valued
variable {H : Type*} [Field H] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  [v : Valued H Γ] [IsTateRing H]

theorem valued_inducing {E : Type*} [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsHuberRing E] [T2Space E] [Nontrivial E]
    (f : H →+* E) (hf : Continuous f) : IsInducing f := by
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (Filter.Tendsto.le_comap ?_) ?_
  · simpa using hf.tendsto 0
  intro U hU
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := H)
  have hO := isBounded_valuationSubring H
  obtain ⟨n, hn⟩ := hO.exists_pow_mul_subset hπ.isTopologicallyNilpotent hU
  let a := π ^ n
  have ha : a ≠ 0 := pow_ne_zero _ hπ.isUnit.ne_zero
  have hfa : f a ≠ 0 := (map_ne_zero f).mpr ha
  have hV : ({f a} : Set E)ᶜ ∈ 𝓝 (0 : E) :=
    isOpen_compl_singleton.mem_nhds (by simpa using hfa.symm)
  obtain ⟨V, hV, h⟩ := isBounded_iff.mp
    ((IsAdicHom.of_isTateRing hf).isBounded_image hO) _ hV
  refine mem_comap.mpr ⟨V, hV, ?_⟩
  intro x hx
  by_cases hxa : v.v x ≤ v.v a
  · have hb : x / a ∈ v.v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v.v).mpr ha))).mpr hxa
    simpa [a,div_mul_cancel₀,ha, mul_div_cancel₀] using
      hn (Set.mul_mem_mul (Set.mem_singleton a) hb)
  · have hx' : x ≠ 0 := by rintro rfl; simp at hxa
    have hb : a / x ∈ v.v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v.v).mpr hx'))).mpr (le_of_not_ge hxa)
    exact (h (Set.mul_mem_mul (show f x ∈ V from hx) (Set.mem_image_of_mem f hb))
      (by rw [← map_mul, mul_div_cancel₀ _ hx']; rfl)).elim

theorem valued_closed [CompleteSpace H] {E : Type*} [CommRing E] [UniformSpace E]
    [IsUniformAddGroup E] [IsTopologicalRing E] [IsHuberRing E] [T2Space E] [Nontrivial E]
    (f : H →+* E) (hf : Continuous f) : IsClosed (Set.range f) :=
  (AddMonoidHom.isUniformInducing_of_isInducing (valued_inducing f hf)).isComplete_range.isClosed

theorem closed_valued_frobenius [CompleteSpace H] (p : ℕ) [Fact p.Prime] [CharP H p] :
    IsClosed ((frobenius H p).fieldRange : Set H) :=
  valued_closed (frobenius H p) (continuous_pow p)

end Valued

section Residue

variable {R : Type} [CommRing R]

theorem dense_residue (v : Spv R) :
    Dense (Subfield.closure (Set.range (residueFieldCompletionMap v)) :
      Set (residueFieldValuation v).Completion) := by
  apply UniformSpace.Completion.denseRange_coe.mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (R ⧸ v.supp)
    (WithVal.equiv (residueFieldValuation v) x)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : algebraMap R (WithVal (residueFieldValuation v)) a /
      algebraMap R (WithVal (residueFieldValuation v)) b = x := by
    apply (WithVal.equiv (residueFieldValuation v)).injective
    rw [map_div₀,WithVal.algebraMap_right_apply,WithVal.algebraMap_right_apply]
    rw [IsScalarTower.algebraMap_eq R (R ⧸ v.supp) v.supp.ResidueField]
    exact h
  rw [← he]
  change UniformSpace.Completion.coeRingHom (_ / _) ∈ _
  rw [map_div₀]
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a,residueFieldCompletionMap_apply v a⟩) (Subfield.subset_closure ⟨b,residueFieldCompletionMap_apply v b⟩)

theorem charP_of_map (p : ℕ) [Fact p.Prime] [CharP R p]
    {E : Type*} [CommRing E] [Nontrivial E] (f : R →+* E) : CharP E p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg f (CharP.cast_eq_zero R p))

variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem valued_surjective_of_roots (v : Spv R) [IsTateRing (residueFieldValuation v).Completion]
    (h : ∀ b : R, ∃ y, y ^ p = residueFieldCompletionMap v b) :
    letI := charP_of_map p (residueFieldCompletionMap v)
    PerfectRing (residueFieldValuation v).Completion p := by
  let _ := charP_of_map p (residueFieldCompletionMap v)
  let H := (residueFieldValuation v).Completion
  apply PerfectRing.ofSurjective
  have he : Subfield.closure (Set.range (residueFieldCompletionMap v)) ≤
      (frobenius H p).fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨b,rfl⟩
    exact RingHom.mem_fieldRange.mpr (h b)
  exact fun x => RingHom.mem_fieldRange.mp
    (closure_minimal he (closed_valued_frobenius p) (dense_residue v x))

theorem perfect_residue_field (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
    (v : Spv R) [IsTateRing (residueFieldValuation v).Completion] :
    letI := charP_of_map p (residueFieldCompletionMap v)
    PerfectRing (residueFieldValuation v).Completion p := by
  refine valued_surjective_of_roots (p := p) v fun b => ?_
  obtain ⟨a,h⟩ := surjective_frobenius R p b
  exact ⟨residueFieldCompletionMap v a, by rw [← map_pow, ← frobenius_def, h]⟩

end Residue

section Gauss

open LocalPerfectoid.Sparse
variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F) {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [CharP F p] [CompleteSpace F]

theorem valued_image_roots (hp : Odd p) {H : Type} [Field H] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Valued H Γ] [IsTateRing H] [CharP H p]
    [CompleteSpace H] (f : B g p →+* H) (hf : Continuous f) (b : B g p) :
    ∃ y : H, y ^ p = f b := by
  by_cases ht : f (T g p) = 0
  · let L := (frobenius H p).fieldRange
    let S := L.toSubring.comap f
    have hc : IsClosed (S : Set (B g p)) :=
      (closed_valued_frobenius (H := H) p).preimage hf
    have he : (i g p).range ≤ S := by
      rintro _ ⟨a,rfl⟩
      have := base_perfect g p
      have : CharP (A g p) p :=
        ((A g p).subtype.charP_iff (A g p).subtype_injective p).mpr inferInstance
      obtain ⟨y,hy⟩ := surjective_frobenius (A g p) p a
      rw [frobenius_def] at hy
      change f (i g p a) ∈ L
      refine RingHom.mem_fieldRange.mpr ⟨f (i g p y),?_⟩
      rw [frobenius_def,← map_pow,← map_pow,hy]
    have h : f b ∈ L := by
      refine generate g hp S hc he ?_ b
      intro q hq h h'
      change f (mono g h') ∈ L
      rw [zero_odd g f (zero_even g f ht) q hq h h']
      exact L.zero_mem
    exact RingHom.mem_fieldRange.mp h
  exact roots_away g f (isUnit_iff_ne_zero.mpr ht) b

/-- Every point, including higher-rank points, has perfectoid completed residue field.
The completion uses the actual valuation of the given point. -/
theorem gauss_perfectoid_residue [IsUltrametricDist F] (hp : Odd p)
    (v : Spv (B g p)) (hv : v.IsContinuous) :
    letI := tate g (Allowed p)
    letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
    IsPerfectoidTateRing p (residueFieldValuation v).Completion := by
  let _ := tate g (Allowed p)
  let _ := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  let _ := charP_of_map p (residueFieldCompletionMap v)
  apply isPerfectoidTateRing_iff_perfectRing.mpr
  exact valued_surjective_of_roots (p := p) v
    (valued_image_roots g hp _ (continuous_residueFieldCompletionMap hv))

end Gauss

end
end LocalPerfectoid.Fibres
