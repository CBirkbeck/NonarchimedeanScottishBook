module

public import LocalPerfectoid.Questions.Q18.Completion
public import TauCeti.RingTheory.Affinoid.FiniteMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Spectral towers of affinoids with finite injective transitions -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Tower
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

private theorem remove_constant {a b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ C * b ^ n) : a ≤ b := by
  rcases hb.eq_or_lt with he | hp
  · simpa [← he] using h 1 (by decide)
  by_contra! hlt
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_div hp |>.mpr hlt)
  obtain ⟨n, hn, hl⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop C))).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hp n)] at hl
  exact hl.not_ge (h n hn)

variable {K : Type} [NontriviallyNormedField K]

/-- No density or divisibility assumption on the value group. -/
theorem isometry_of_embedding {A B : Type} [NormedCommRing A] [NormedCommRing B]
    [NormedAlgebra K A] [NormedAlgebra K B]
    (hA : IsPowMul (‖·‖ : A → ℝ)) (hB : IsPowMul (‖·‖ : B → ℝ))
    (f : A →ₐ[K] B) (hf : IsEmbedding f) : Isometry f := by
  let g : A →L[K] B := ⟨f.toLinearMap, hf.continuous⟩
  obtain ⟨C, hC⟩ := g.antilipschitz_of_isEmbedding hf
  have h₁ (a : A) : ‖f a‖ ≤ ‖g‖ * ‖a‖ := g.le_opNorm a
  have h₂ (a : A) : ‖a‖ ≤ C * ‖f a‖ := by
    have h := hC.le_mul_dist a 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    exact h
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  apply le_antisymm
  · apply remove_constant (C := ‖g‖) (norm_nonneg _)
    intro n hn
    rw [← hA _ hn, ← hB _ hn, ← map_pow]
    exact h₁ _
  · apply remove_constant (C := (C : ℝ)) (norm_nonneg _)
    intro n hn
    rw [← hA _ hn, ← hB _ hn, ← map_pow]
    exact h₂ _

variable [IsUltrametricDist K] [CompleteSpace K]
    {A : ℕ → Type} [∀ i, NormedCommRing (A i)] [∀ i, NormedAlgebra K (A i)]
    [∀ i, IsUltrametricDist (A i)] [∀ i, CompleteSpace (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →ₐ[K] A j)
    (aff : ∀ i, IsAffinoidAlgebra K (A i))
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ))
    (fin : ∀ i j h, (σ i j h).Finite)
    (inj : ∀ i j h, Function.Injective (σ i j h))

include aff hA fin inj in
theorem affinoid_isometry (i j : ℕ) (h : i ≤ j) :
    Isometry (σ i j h).toRingHom := by
  have : IsNoetherianRing (A i) := (aff i).isNoetherianRing
  exact isometry_of_embedding (hA i) (hA j) (σ i j h)
    ((aff j).isClosedEmbedding_of_finite_injective _ (fin i j h) (inj i j h)).isEmbedding

variable [DirectedSystem A (fun i j h ↦ (σ i j h).toRingHom)]

/-- Construct the limit from a directed system of spectral affinoids. The
finite-level test uses no externally supplied presentation of the limit. -/
theorem affinoid_perfectoid_iff (p : ℕ) [Fact p.Prime] :
    letI : ∀ i, IsTateRing (A i) := fun i ↦ IsTateRing.of_normedAlgebra K (A i)
    IsPerfectoidTateRing p (Limit (fun i j h ↦ (σ i j h).toRingHom)
      (affinoid_isometry σ aff hA fin inj)) ↔
    TraceCriterion p A (fun i j h ↦ (σ i j h).toRingHom) := by
  let : ∀ i, IsTateRing (A i) := fun i ↦ IsTateRing.of_normedAlgebra K (A i)
  exact perfectoid_iff _ _ p hA (algebraMap K (A 0))

end ScottishEighteen.Tower
end
