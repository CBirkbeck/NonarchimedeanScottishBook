module

public import LocalPerfectoid.Questions.Q27.BranchReduced

/-! # Flat restriction of a double over a principal ideal ring -/

public section
namespace ScottishTwentySeven
open scoped nonZeroDivisors

variable {C R B : Type} [CommRing C] [IsPrincipalIdealRing C]
    [CommRing R] [CommRing B]

private theorem flat_regular (φ : R →+* B) (hf : φ.Flat) (r : R) (hr : r ∈ R⁰) :
    φ r ∈ B⁰ := by
  let := φ.toAlgebra
  have : Module.Flat R B := (RingHom.flat_algebraMap_iff).mp hf
  have h : IsSMulRegular B r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ h ?_
  change r • x = r • (0 : B)
  rw [smul_zero, Algebra.smul_def]
  exact hx

/-- Away from the conductor, restriction to each branch leaves only
one generator of each maximal ideal. -/
theorem reduced_for_branch [IsNoetherianRing B] [IsJacobsonRing B]
    (g : C →+* R) (hg : ∀ c : C, c ≠ 0 → g c ∈ R⁰)
    (φ : R →+* B) (hf : φ.Flat)
    (hm : ∀ q : Ideal B, q.IsMaximal → (q.comap φ).map φ = q)
    (e : R) (he : e ∈ R⁰)
    (hs : ∀ q : Ideal B, q.IsMaximal → φ e ∉ q →
        ∃ s : R, φ s ∉ q ∧ ∀ a : R, ∃ y : C, s * a = s * g y) :
    IsReduced B := by
  refine reduced_of_principal_off (φ e) (flat_regular φ hf e he) ?_
  intro q hq hne
  obtain ⟨s, hns, hg'⟩ := hs q hq hne
  let m := q.comap (φ.comp g)
  obtain ⟨c, hc⟩ := (Submodule.isPrincipal_iff m).mp (IsPrincipalIdealRing.principal m)
  have hc' : c ∈ m := hc.symm ▸ Submodule.subset_span (Set.mem_singleton c)
  refine ⟨φ s, φ (g c), hns, hc', ?_, ?_⟩
  · by_cases h : c = 0
    · left
      rw [h, map_zero, map_zero]
    exact Or.inr (flat_regular φ hf _ (hg c h))
  let I : Ideal B := Submodule.comap (LinearMap.mulLeft B (φ s)) (Ideal.span {φ (g c)})
  have hi : q ≤ I := by
    rw [← hm q hq, Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨y, hy⟩ := hg' a
    have hmy : y ∈ m := by
      have hb : φ s * φ (g y) ∈ q := by
        rw [← map_mul, ← hy, map_mul]
        exact q.mul_mem_left _ ha
      exact (hq.isPrime.mem_or_mem hb).resolve_left hns
    have hcdiv : c ∣ y := by
      apply Ideal.mem_span_singleton.mp
      change y ∈ (C ∙ c : Submodule C C)
      rwa [← hc]
    change φ s * φ a ∈ Ideal.span {φ (g c)}
    rw [← map_mul, hy, map_mul, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (map_dvd φ (map_dvd g hcdiv)) _
  exact fun y hy ↦ Ideal.mem_span_singleton.mp (hi hy)

end ScottishTwentySeven
