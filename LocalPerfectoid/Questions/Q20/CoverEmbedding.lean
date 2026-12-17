module
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology
public import LocalPerfectoid.Questions.Q20.FlatModule

/-! # Reflecting the topology of an integral cover after inverting the parameter -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter TensorProduct
open scoped Pointwise nonZeroDivisors

theorem reflect_divisibility {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
    {π : R} (hf : FlatAt π C) (n : ℕ) (a : R)
    (ha : algebraMap R C π ^ n ∣ algebraMap R C a) : π ^ n ∣ a := by
  let I := Ideal.span ({π ^ n} : Set R)
  let Q := R ⧸ I
  let i : R →+* Q := Ideal.Quotient.mk I
  have hπ : i (π ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hf.pure (M := Q) ⟨n, fun x ↦ by
    rw [Algebra.smul_def]
    change i (π ^ n) * x = _
    rw [hπ, zero_mul]⟩
  obtain ⟨b, hb⟩ := ha
  change i a ⊗ₜ[R] (1 : C) = (0 : Q) ⊗ₜ[R] (1 : C)
  have he (x : R) : i x = x • (1 : Q) := Algebra.algebraMap_eq_smul_one x
  rw [he, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hb, ← map_pow, ← Algebra.smul_def,
    ← TensorProduct.smul_tmul, ← he, hπ, zero_tmul, zero_tmul]

variable {A : Type} [CommRing A] [UniformSpace A]
   [IsTopologicalRing A] [IsTateRing A] [T2Space A] [IsUniform A]

local notation "R" => powerBoundedSubring A

theorem cover_embedding {π : R} (hπ : IsPseudoUniformizer (π : A))
    {C : Type} [CommRing C] [Algebra (R) C] (hf : FlatAt π C)
    (hr : algebraMap (R) C π ∈ C⁰)
    (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Algebra C S]
    [IsLocalization.Away (algebraMap (R) C π) S]
    (hb : (𝓝 (0 : S)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd (algebraMap (R) C π) S n : Set S))) :
    ∃ f : A →+* S, IsEmbedding f ∧
      ∀ x : R, f (x : A) = algebraMap C S (algebraMap (R) C x) := by
  have : IsLocalization.Away π A :=
    (R).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring A)
      π hπ.isTopologicallyNilpotent hπ.isUnit
  let i := algebraMap (R) C
  let j := algebraMap C S
  have hj : Function.Injective j :=
    IsLocalization.injective S (Submonoid.powers_le.mpr hr)
  have hu : IsUnit (j.comp i π) := IsLocalization.Away.algebraMap_isUnit _
  let f : A →+* S := IsLocalization.Away.lift π hu
  have h (x : R) : f (x : A) = j (i x) := IsLocalization.Away.lift_eq π hu x
  refine ⟨f, IsInducing.isEmbedding ?_, h⟩
  apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
  have hh := hπ.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hπ π.property)
  apply hh.eq_of_same_basis
  refine (hb.comap f).congr (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
  ext x
  rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]
  change f x ∈ awayNhd (i π) S n ↔ x ∈ (π : A) ^ n • (R : Set A)
  rw [mem_awayNhd, Set.mem_smul_set]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj π x
    change x * (π : A) ^ m = a.val at ha
    have hd : i π ^ (n + m) ∣ i a := by
      refine ⟨b, hj ?_⟩
      change j (i π ^ n * b) = _ at hb
      rw [← h, ← ha, map_mul, map_pow, h, ← hb, ← map_pow j, ← map_mul j]
      congr 1
      rw [pow_add, mul_right_comm]
    obtain ⟨c, hc⟩ := reflect_divisibility hf (n + m) a hd
    refine ⟨c.val, c.property, ?_⟩
    apply (hπ.isUnit.pow m).mul_left_inj.mp
    rw [ha, hc, Subring.coe_mul, Subring.coe_pow, pow_add, smul_eq_mul, mul_right_comm]
  · rintro ⟨a, ha, rfl⟩
    let c : R := ⟨a, ha⟩
    refine ⟨i c, ?_⟩
    change j (i π ^ n * i c) = f ((π : A) ^ n * c.val)
    rw [map_mul, map_pow, map_mul, map_pow, h, h]

end ScottishTwenty.Purity
end
