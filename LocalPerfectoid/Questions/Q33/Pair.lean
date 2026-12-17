module
public import LocalPerfectoid.Questions.Q33.Tate

/-! # A pair of definition with explicit norm bounds -/

@[expose] public section
namespace ScottishThirtyThree.Laurent
open TauCeti.Huber

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A]
  (p : ℕ) [hp : Fact p.Prime] (h : ∀ a : A, ‖a ^ p‖ = ‖a‖ ^ p)
  (hpA : ‖(p : A)‖ ≤ Real.exp (-1))

include h hpA in
/-- The chosen ideal of definition consists of the multiples of the Laurent parameter
in the power-bounded subring. Every power satisfies the matching norm bound. -/
theorem pair_exists : ∃ Q : PairOfDefinition (B A), t A ∈ Q.idealImage 1 ∧
    ∀ (n : ℕ) (b : B A), b ∈ Q.idealImage n → ‖b‖ ≤ Real.exp (-1) ^ n := by
  let : IsUniform (B A) := IsUniform.of_isPowMul (pseudo_t A) (powMul p h (hpA.trans_lt small))
  let O := powerBoundedSubring (B A)
  have ball (x : B A) : x ∈ O ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (pb_iff p h hpA x)
  have ht : t A ∈ O := (ball _).mpr ((norm_T A 1).trans_le small.le)
  have ho := isOpen_powerBoundedSubring (B A)
  have hb := IsUniform.isBounded_powerBoundedSubring (A := B A)
  let Q := PairOfDefinition.ofIsPseudoUniformizer O ho hb (pseudo_t A) ht
  have he : Q.ringOfDefinition = O :=
    PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition _ _ _ _ _
  let z : Q.ringOfDefinition := ⟨t A, by rw [he]; exact ht⟩
  have hi : Q.idealOfDefinition = Ideal.span {z} := by
    ext x
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ :=
        (PairOfDefinition.mem_ofIsPseudoUniformizer_idealOfDefinition O ho hb (pseudo_t A) ht).mp hx
      exact ⟨⟨y, by rw [he]; exact hy⟩, Subtype.ext hxy.symm⟩
    · rintro ⟨y, rfl⟩
      exact (PairOfDefinition.mem_ofIsPseudoUniformizer_idealOfDefinition O ho hb
        (pseudo_t A) ht).mpr ⟨y, he ▸ y.property, rfl⟩
  refine ⟨Q, (Q.mem_idealImage _).mpr ⟨z, by rw [pow_one, hi]; exact Ideal.subset_span rfl, rfl⟩,
    fun n b hmem ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (Q.mem_idealImage _).mp hmem
  rw [hi, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have hy : ‖(y : B A)‖ ≤ 1 := (ball _).mp (he ▸ y.property)
  change ‖t A ^ n * (y : B A)‖ ≤ _
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
    ((_root_.norm_pow_le _ _).trans_eq (congrArg (· ^ n) (norm_T A 1))))

end ScottishThirtyThree.Laurent
