module

public import LocalPerfectoid.Questions.Q25.ComponentConductor
public import LocalPerfectoid.Questions.Q25.ComponentOrbit
public import LocalPerfectoid.Questions.Q25.PowerDeep

/-! # Approximation with a common denominator on reduced affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] [IsReduced A] (hA : IsAffinoidAlgebra K A)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [IsPerfectoidField p K]
    (f : A →ₐ[K] A) (hf : f.Finite)
    (hs : ∀ j : minimalPrimes A, ∀ x, f x ∈ j.val ↔ x ∈ j.val)

local notation "s" => supSeminorm K

omit [IsReduced A] in
include hf hs in
theorem on_component (H : Condition hA f p) (j : minimalPrimes A)
    (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ x, s x ≤ 1 → ∃ z : A ⧸ j.val,
      s (Ideal.Quotient.mk j.val ((f ^ n) x) - z ^ (p ^ e)) ≤ ε := by
  have : j.val.IsPrime := j.property.1.1
  have := hA.isClosed_ideal j.val
  let g := component f j.val (hs j)
  let q := Ideal.Quotient.mkₐ K j.val
  let hB := hA.quotient j.val
  have H' : Condition hB g p := condition_ascent hA hB hB f g q p
    (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) (fun _ ↦ rfl) H
  obtain ⟨m, hm⟩ := domain_deep hB p g (component_finite f hf _ _) (component_injective f _ _)
    H' e hε
  refine ⟨m, fun n hn x hx ↦ ?_⟩
  rw [← component_iterate f j.val (hs j)]
  exact hm n hn (q x) ((hA.supSeminorm_map_le hB q x).trans hx)

include hf hs in
theorem component_uniform (H : Condition hA f p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ x, s x ≤ 1 → ∃ z, s ((f ^ m) x - z ^ p) ≤ δ := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have := (isPerfectoidField_iff_perfectRing (K := K) (p := p)).mp
    (inferInstance : IsPerfectoidField p K)
  have := hA.isNoetherianRing
  let := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  obtain ⟨h, hh, hc⟩ := conductor (A := A)
  obtain ⟨e, he⟩ := height hA p
  obtain ⟨ε, hε, hc'⟩ := cancel hA p e (finite p e hA) (h ^ (p ^ e)) (he h hh) hδ
  let C := s (h ^ (p ^ e)) + 1
  have hlt : s (h ^ (p ^ e)) < C := lt_add_one _
  have hC : 0 < C := (supSeminorm_nonneg _).trans_lt hlt
  choose l hl using fun j ↦ on_component hA p f hf hs H j e (div_pos hε hC)
  let m := Finset.univ.sup l
  refine ⟨m, fun x hx ↦ ?_⟩
  choose z hz using fun j ↦ hl j m (Finset.le_sup (f := l) (Finset.mem_univ j)) x hx
  obtain ⟨y, hy⟩ := hc z
  apply hc' _ y
  obtain ⟨J, hJ, hE⟩ := hA.exists_mem_minimalPrimes_supSeminorm_eq
    (h ^ (p ^ e) * (f ^ m) x - y ^ (p ^ e))
  let j : minimalPrimes A := ⟨J, hJ⟩
  rw [← hE, map_sub, map_mul, map_pow _ y, hy j, mul_pow, ← map_pow, ← mul_sub]
  refine ((hA.quotient J).supSeminorm_mul_le _ _).trans_lt ?_
  have hJlt : s (Ideal.Quotient.mk J (h ^ (p ^ e))) < C :=
    (hA.supSeminorm_map_le (hA.quotient J) (Ideal.Quotient.mkₐ K J) _).trans_lt hlt
  refine (mul_le_mul_of_nonneg_left (hz j) (supSeminorm_nonneg _)).trans_lt ?_
  exact (mul_lt_mul_of_pos_right hJlt (div_pos hε hC)).trans_eq (mul_div_cancel₀ _ hC.ne')

end ScottishTwentyFive.Eventual.EqualChar
end
