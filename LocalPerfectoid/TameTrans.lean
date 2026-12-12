module

public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

/-!
# Algebraic limits in the completed perfect closure

Every conjugation over a nontrivially valued complete field acts by isometries
on its algebraic closure. It fixes the entire purely inseparable tower, so an
algebraic limit of points of the tower has only one conjugate. For a trivially
valued base the sequence is eventually constant.
-/

open Filter Topology

namespace ScottishBookTame

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
variable (p : ℕ)

private theorem pow_mem_of_fixed
    (F : Type) [Field F] [ExpChar F p]
    {L : Type} [Field L] [Algebra F L] [IsAlgClosure F L] (y : L)
    (hfix : ∀ σ : L ≃ₐ[F] L, σ y = y) :
    ∃ n : ℕ, y ^ p ^ n ∈ (algebraMap F L).range := by
  classical
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem, Polynomial.natSepDegree_eq_of_isAlgClosed L]
  apply Finset.card_eq_one.mpr
  refine ⟨y, ?_⟩
  ext z
  rw [Finset.mem_singleton, ← Finset.mem_coe, ← Polynomial.rootSet_def,
    ← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral y)]
  constructor
  · intro h
    obtain ⟨σ, he⟩ := isConjRoot_iff_exists_algEquiv.mp h
    exact σ.injective (he.trans (hfix σ).symm)
  · rintro rfl
    exact .refl

private theorem limit_pure_aux
    (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [ExpChar F p]
    {L : Type} [NormedField L] [NormedAlgebra F L] [IsAlgClosure F L]
    (y : L) (u : ℕ → L) (hu : Tendsto u atTop (𝓝 y))
    (hp : ∀ n, u n ^ p ^ n ∈ (algebraMap F L).range) :
    ∃ n : ℕ, y ^ p ^ n ∈ (algebraMap F L).range := by
  let : ExpChar L p := expChar_of_injective_algebraMap (algebraMap F L).injective p
  refine pow_mem_of_fixed p F y ?_
  intro σ
  have hi : Isometry σ := by
    apply AddMonoidHomClass.isometry_of_norm
    intro z
    rw [NormedAlgebra.norm_eq_spectralNorm F, NormedAlgebra.norm_eq_spectralNorm F,
      ← spectralNorm_eq_of_equiv σ]
  have hf : σ ∘ u = u := by
    funext n
    apply iterateFrobenius_inj L p n
    change (σ (u n)) ^ p ^ n = u n ^ p ^ n
    obtain ⟨a, ha⟩ := hp n
    rw [← map_pow, ← ha, σ.commutes]
  exact tendsto_nhds_unique (hi.continuous.continuousAt.tendsto.comp hu) (hf.symm ▸ hu)

variable [Fact p.Prime] [CharP K p]

/-- A limit of purely inseparable elements of increasing exponents over a closed
subfield, if algebraic over that subfield, is itself purely inseparable. -/
theorem limit_pure (E : Subfield K) (hc : IsClosed (E : Set K)) (x : K) (s : ℕ → K)
    (hs : Tendsto s atTop (𝓝 x)) (hp : ∀ n, (s n) ^ (p ^ n) ∈ E)
    (ha : IsAlgebraic E x) : ∃ r : ℕ, x ^ (p ^ r) ∈ E := by
  have pp := (Fact.out : Nat.Prime p).pos
  by_cases hn : ∃ a : E, a ≠ 0 ∧ ‖a‖ ≠ 1
  · let : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne hn
    let : CompleteSpace E := hc.isComplete.completeSpace_coe
    let A := algebraicClosure E K
    let : NormedAlgebra E A := ⟨by
      intro r z
      rw [Algebra.smul_def, norm_mul]
      exact le_rfl⟩
    let y : A := ⟨x, mem_algebraicClosure_iff.mpr ha⟩
    let u : ℕ → A := fun n ↦ ⟨s n, mem_algebraicClosure_iff.mpr
      (IsAlgebraic.of_pow (pow_pos pp n)
        (isAlgebraic_algebraMap (A := K) (⟨_, hp n⟩ : E)))⟩
    have hu : Tendsto u atTop (𝓝 y) := tendsto_subtype_rng.mpr hs
    have hp' : ∀ n, u n ^ p ^ n ∈ (algebraMap E A).range := by
      intro n
      exact ⟨⟨_, hp n⟩, Subtype.ext (A.coe_pow (u n) (p^n)).symm⟩
    obtain ⟨r, a, he⟩ := limit_pure_aux p E y u hu hp'
    refine ⟨r, ?_⟩
    have h' : (a : K) = x ^ p ^ r := (congrArg Subtype.val he).trans (A.coe_pow _ _)
    exact h' ▸ a.property
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq 1 one_pos
    have he : ∀ᶠ n in atTop, s n = s N := by
      refine eventually_atTop.mpr ⟨N, ?_⟩
      intro n hle
      by_contra h
      have he : (s n - s N) ^ p ^ n ∈ E := by
        rw [sub_pow_char_pow]
        refine E.sub_mem (hp n) ?_
        rw [← Nat.add_sub_of_le hle, pow_add, pow_mul]
        exact E.pow_mem (hp N) _
      apply hn
      refine ⟨⟨_, he⟩, fun h0 ↦ pow_ne_zero _ (sub_ne_zero.mpr h) (congrArg Subtype.val h0), ?_⟩
      change ‖(s n - s N) ^ p ^ n‖ ≠ 1
      rw [norm_pow]
      have hlt := hN n hle N le_rfl
      rw [dist_eq_norm] at hlt
      exact (pow_lt_one₀ (norm_nonneg _) hlt (pow_pos pp n).ne').ne
    have hnx : x = s N :=
      tendsto_nhds_unique hs (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))
    exact ⟨N, hnx.symm ▸ hp N⟩

end ScottishBookTame
