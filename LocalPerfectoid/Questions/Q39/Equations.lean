module

public import LocalPerfectoid.Questions.Q39.Pointwise

/-! # The denominator-one test as equations over the coefficient ring -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

/-- In arity k the entries lie in the k-th power of the ideal. -/
def Entries (x : Cochains R α k) := Alternates x ∧ ∀ t, x t ∈ ideal f ^ k

/-- Only alternating arrays, ideal membership and linear equations occur
in this test. The source and target exponents are both one. -/
def Equations (π w : R) (j : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
    ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
      ∀ (i : Fin j) (x : Cochains R ι (i.val + 2)), Entries g x → differential g _ x = 0 →
        ∃ y : Cochains R (ι × κ) (i.val + 1), Entries (combine g h) y ∧
          ∀ t, differential (combine g h) _ y t =
            w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t))

theorem entries_iff (x : Cochains R α k) : x ∈ terms f 1 k ↔ Entries f x := by
  change Alternates x ∧ IntegralArray (ideal f) 1 x ↔ _
  simp only [IntegralArray, Nat.mul_one, Entries]

theorem equations_iff (π w : R) (j : ℕ) : Equations π w j ↔ OneTest π w j := by
  have eq {ι κ : Type} (g : ι → R) (h : κ → R) (i : Fin j) :
      (∀ x, w • refineClasses g h (le_refl 1) (i.val + 1) x = 0) ↔
      ∀ (x : Cochains R ι (i.val + 2)), Entries g x → differential g _ x = 0 →
        ∃ y : Cochains R (ι × κ) (i.val + 1), Entries (combine g h) y ∧
          ∀ t, differential (combine g h) _ y t =
            w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t)) := by
    rw [refinement_equations]
    simp only [entries_iff, pow_one]
    constructor
    · intro hx x ha hd
      obtain ⟨y, hy, he⟩ := hx x ha hd
      refine ⟨y, hy, fun t ↦ ?_⟩
      rw [he]
      simp [productPull, pull_apply]
    intro hx x ha hd
    obtain ⟨y, hy, he⟩ := hx x ha hd
    refine ⟨y, hy, ?_⟩
    funext t
    simpa [productPull, pull_apply] using he t
  constructor
  · intro H ι _ _ g hg
    obtain ⟨κ, hκ, hne, h, hh, ht⟩ := H g hg
    exact ⟨κ, hκ, hne, h, hh, fun i ↦ (eq g h i).mpr (ht i)⟩
  intro H ι _ _ g hg
  obtain ⟨κ, hκ, hne, h, hh, ht⟩ := H g hg
  exact ⟨κ, hκ, hne, h, hh, fun i ↦ (eq g h i).mp (ht i)⟩

open TauCeti.Huber in
/-- The unconditional comparison for a presentation ring. The left side
tests individual classes on the chart rings. -/
theorem point_iff_equations {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [TopologicalSpace O] [NonarchimedeanRing O] (ϖ : O) [IsCompleteRankOneBase O ϖ]
    [Algebra O R] {d : ℕ} (p : restrictedMvPowerSeriesCompletion d O →ₐ[O] R)
    (hp : Function.Surjective p) (ht : Submodule.torsionBy O R ϖ = ⊥) (w : R) (j : ℕ) :
    PointTest (algebraMap O R ϖ) w j ↔ Equations (algebraMap O R ϖ) w j := by
  have ha := isAdmissibleAlgebra_of_torsionBy_eq_bot ϖ p hp ht
  have := IsTopologicallyFinitePresentation.isCoherentRing ϖ ha.isTopologicallyFinitePresentation
  rw [equations_iff, point_iff_one]

section Transfer

variable {j : ℕ} (π : R) (G : Fin j → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]

/-- The two geometric inputs for applying the test to another family of
groups. These must be proved separately for integral adic cohomology. -/
structure ComparisonData where
  toGroup : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
    ∀ i : Fin j, H g (i.val + 1) →ₗ[R] G i
  represents : ∀ i (y : G i),
    ∃ (ι : Type) (_inst : Fintype ι) (_hne : Nonempty ι) (g : ι → R) (hg : Admissible g π)
      (x : H g (i.val + 1)), toGroup g hg i x = y
  detects : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R) (hg : Admissible g π)
    (i : Fin j) (x : H g (i.val + 1)), toGroup g hg i x = 0 ↔ Vanishes g π x

/-- Conditional on the geometric comparison, bounds depending on degree
are equivalent to one exponent in the purely ring-theoretic equations. -/
theorem bounded_iff [TauCeti.IsCoherentRing R] (C : ComparisonData π G) :
    (∀ i, ∃ n : ℕ, ∀ y : G i, π ^ n • y = 0) ↔ ∃ N : ℕ, Equations π (π ^ N) j := by
  constructor
  · intro h
    choose n hn using h
    obtain ⟨N, hN⟩ := common n
    refine ⟨N, (equations_iff ..).mpr ((point_iff_one ..).mp ?_)⟩
    intro ι _ _ g hg i x
    apply (C.detects g hg i _).mp
    rw [map_smul, ← Nat.sub_add_cancel (hN i), pow_add, mul_smul, hn, smul_zero]
  rintro ⟨N, he⟩ i
  have h : PointTest π (π ^ N) j := one_implies_point ((equations_iff ..).mp he)
  refine ⟨N, fun y ↦ ?_⟩
  obtain ⟨ι, hi, hne, g, hg, x, rfl⟩ := C.represents i y
  rw [← map_smul]
  exact (C.detects g hg i _).mpr (h g hg i x)

end Transfer

end ScottishThirtyNine.Charts
end
