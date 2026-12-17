module

public import LocalPerfectoid.Questions.Q39.Diagonal
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Coherent

/-! # One auxiliary list and denominator one, simultaneously in a finite range

The quantified condition on alternating chart cohomology below uses no
stabilization bound on the graded resolution. Its identification with an
annihilation condition for adic sheaf cohomology is a separate question. -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

def Admissible (π : R) := ∃ n : ℕ, π ^ n ∈ ideal f

theorem admissible_product (h : β → R) {π : R} (hf : Admissible f π)
    (hh : Admissible h π) : Admissible (combine f h) π := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hh
  refine ⟨a + b, ?_⟩
  rw [ideal, span_combine, pow_add]
  exact Ideal.mul_mem_mul ha hb

theorem admissible_diagonal [Fintype α] {π : R} (hf : Admissible f π)
    (hm : m ≤ n) (hc : (m - 1) * Fintype.card α < n) :
    Admissible (diagonal f m n) π := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * n, ?_⟩
  rw [ideal, span_diagonal f hm hc, pow_mul]
  exact Ideal.pow_mem_pow ha n

/-- The simple test on numerator cohomology. Both exponents are one. -/
def OneTest (π w : R) (j : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
    ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
      ∀ (i : Fin j) x, w • refineClasses g h (le_refl 1) (i.val + 1) x = 0

/-- Each source denominator is allowed its own auxiliary list. Each list
must work for all classes coming from that level in degrees 1 through j. -/
def ChartTest (π w : R) (j : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π → ∀ m,
    ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
      ∀ (i : Fin j) x, w • restrictClasses g h (i.val + 1) (realizeClass g (i.val + 1) m x) = 0

theorem one_implies_chart {π w : R} {j : ℕ} (H : OneTest π w j) : ChartTest π w j := by
  intro ι _ _ g hg m
  let N := m + (m - 1) * Fintype.card ι + 1
  have hm : m ≤ N := by unfold N; omega
  have hc : (m - 1) * Fintype.card ι < N := by unfold N; omega
  obtain ⟨κ, hκ, hne, h, hh, ht⟩ := H _ (admissible_diagonal g hg hm hc)
  refine ⟨κ, hκ, hne, h, hh, fun i x ↦ ?_⟩
  have ht' := recover_source g h w hm (by unfold N; omega) hc _ (ht i) x
  rw [naturality g h hm, ← map_smul, ht', map_zero]

/-- Coherence suffices to pass from individual primitives to a single
product list at level one in all the specified degrees. -/
theorem chart_iff_one [TauCeti.IsCoherentRing R] (π w : R) (j : ℕ) :
    ChartTest π w j ↔ OneTest π w j := by
  refine ⟨?_, one_implies_chart⟩
  intro H ι _ _ g hg
  obtain ⟨κ, hκ, hne, h, hh, ht⟩ := H g hg 1
  have lev (i : Fin j) : ∃ r, ∃ hr : 1 ≤ r,
      ∀ x, w • refineClasses g h hr (i.val + 1) x = 0 := by
    have := level_coherent g (i.val + 1) 1
    exact uniform_at g h w (i.val + 1) 1 (ht i)
  choose r hr he using lev
  obtain ⟨s, hs⟩ := common r
  let l := max 1 s
  have hl : 1 ≤ l := le_max_left _ _
  let N := l + (l - 1) * Fintype.card (ι × κ) + 1
  have hN : l ≤ N := by unfold N; omega
  have hc : (l - 1) * Fintype.card (ι × κ) < N := by unfold N; omega
  let F := combine g h
  refine ⟨_, inferInstance, inferInstance, diagonal F l N,
    admissible_diagonal F (admissible_product g h hg hh) hN hc, fun i ↦ ?_⟩
  apply product_level_one w g h hl hN hc i.val
  intro x
  have hir : r i ≤ l := (hs i).trans (le_max_right _ _)
  have e := congrArg (step F (i.val + 1) (r i) l hir) (he i x)
  rw [map_smul, map_zero, step_refine_trans] at e
  exact e

open TauCeti.Huber in
/-- In particular this applies to a torsion-free quotient of the integral
restricted power series algebra over a complete rank-one valuation ring. -/
theorem integral_criterion {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [TopologicalSpace O] [NonarchimedeanRing O] (ϖ : O) [IsCompleteRankOneBase O ϖ]
    [Algebra O R] {d : ℕ} (p : restrictedMvPowerSeriesCompletion d O →ₐ[O] R)
    (hp : Function.Surjective p) (ht : Submodule.torsionBy O R ϖ = ⊥) (w : R) (j : ℕ) :
    ChartTest (algebraMap O R ϖ) w j ↔ OneTest (algebraMap O R ϖ) w j := by
  have ha := isAdmissibleAlgebra_of_torsionBy_eq_bot ϖ p hp ht
  have := IsTopologicallyFinitePresentation.isCoherentRing ϖ ha.isTopologicallyFinitePresentation
  exact chart_iff_one _ _ _

end ScottishThirtyNine.Charts
end
