module

public import LocalPerfectoid.Questions.Q39.AnalyticArray
public import LocalPerfectoid.Questions.Q39.Equations

/-! # Denominator one for actual integral adic cohomology

The analytic and chart tests are equivalent by a single reduction
modulo π^(N+1). Degree zero requires lifting an analytic class. In
positive degrees the image of a scaled integral lift vanishes by the
chart test one degree lower.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace
  Center Center.Fibre Center.Fibre.Tuple Inverse
open scoped Integral nonZeroDivisors

variable {B : Type} [CommRing B] {R : Subring B} {π : R}
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B] {P : PairOfDefinition B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) (hπ : IsPseudoUniformizer (π : B))
  (ho : IsOpen (R : Set B))

section Algebra
variable {A : Type} [CommRing A] {p : A} {m q : ℕ}
    {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → A) (h : β → A)

theorem flatten (hh : Admissible h p) (x : H f p m q) (u : closed (combine f h) (q + 1))
    (he : EventuallyZero (combine f h) p m
      (pullClasses f h p m q x - reduceClass (combine f h) p m q u)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (g : κ → A),
      Admissible g p ∧ ∃ v : closed (combine f g) (q + 1),
        pullClasses f g p m q x = reduceClass (combine f g) p m q v := by
  obtain ⟨γ, hγ, hne, g, hg, hz⟩ := he
  rw [map_sub, pull_reduce] at hz
  refine ⟨β × γ, inferInstance, inferInstance, combine h g, admissible_product h g hh hg,
    Reindex.cocycles _ (combine_assoc f h g) _ (restrictCycles (combine f h) g _ u), ?_⟩
  rw [← pullClasses_assoc f h g p x, sub_eq_zero.mp hz]
  rfl

end Algebra

include hπ ho in
theorem range_iff_point (N j : ℕ) :
    (∀ k : Fin (j + 1), ∀ z : Integral.H hR hP hs (k.val + 1), π ^ N • z = 0) ↔
      PointTest π (π ^ N) (j + 1) := by
  have hp : π ∈ R⁰ := mem_nonZeroDivisors_of_injective (f := R.subtype)
    Subtype.val_injective hπ.isUnit.mem_nonZeroDivisors
  have hn : N + 1 ≠ 0 := Nat.succ_ne_zero N
  rw [Integral.range_iff_modMult hR hP hs hπ N j,
    Integral.bounded_iff_modMult_lift hR hP hs hπ N 0]
  constructor
  · rintro ⟨hz, hp'⟩
    apply (point_iff_weak_lift hp N j).mpr
    intro α _ _ f hf q
    induction q using Fin.cases with
    | zero =>
      intro x
      change H f π (N + 1) 0 at x
      obtain ⟨y, hy⟩ := hz (analytic hR hP hs hπ ho hn hf 0 x)
      obtain ⟨β, hβ, he, h, hh, u, hu⟩ := Integral.toZero_extend hR hP hs hπ f hf y
      refine flatten (q := 0) f h hh (π ^ N • x) u ?_
      apply (analytic_zero hR hP hs hπ ho hn (admissible_product f h hf hh) _).mp
      rw [map_sub, analytic_pull hR hP hs hπ ho hn hf hh, analytic_smul, analytic_reduce_zero, hu,
        hy, sub_self]
    | succ k =>
      intro x
      have hx := hp' k (analytic hR hP hs hπ ho hn hf (k.val + 1) x)
      rw [← analytic_smul] at hx
      obtain ⟨β, hβ, he, h, hh, hu⟩ := (analytic_zero hR hP hs hπ ho hn hf _).mp hx
      exact ⟨β, hβ, he, h, hh, 0, hu.trans (map_zero (reduceClass _ _ _ _)).symm⟩
  intro ht
  have hl : LiftTest π N j := (point_iff_lift hp N j).mp ht
  constructor
  · intro y
    obtain ⟨α, hα, he, f, hf, x, rfl⟩ := analytic_surjective hR hP hs hπ ho hn 0 y
    obtain ⟨β, hβ, hne, h, hh, u, hu⟩ := hl f hf 0 x
    change closed (combine f h) 1 at u
    change pullClasses f h π (N + 1) 0 (π ^ N • x) = reduceClass (combine f h) π (N + 1) 0
      (π ^ N • u) at hu
    refine ⟨Integral.toZero hR hP hs hπ (combine f h) (admissible_product f h hf hh)
      (π ^ N • u), ?_⟩
    rw [← analytic_reduce_zero hR hP hs hπ ho hn, ← analytic_smul,
      ← analytic_pull hR hP hs hπ ho hn hf hh]
    exact congrArg (analytic hR hP hs hπ ho hn (admissible_product f h hf hh) 0) hu.symm
  intro k y
  obtain ⟨α, hα, he, f, hf, x, rfl⟩ := analytic_surjective hR hP hs hπ ho hn (k.val + 1) y
  obtain ⟨β, hβ, hne, h, hh, u, hu⟩ := hl f hf k.succ x
  change pullClasses f h π (N + 1) (k.val + 1) (π ^ N • x) =
    reduceClass (combine f h) π (N + 1) (k.val + 1) (π ^ N • u) at hu
  rw [← analytic_smul, ← analytic_pull hR hP hs hπ ho hn hf hh, hu, analytic_zero]
  obtain ⟨γ, hγ, hne', g, hg, he'⟩ := ht (combine f h) (admissible_product f h hf hh)
    k.castSucc (integralClass (combine f h) (k.val + 1) u)
  refine ⟨γ, hγ, hne', g, hg, ?_⟩
  rw [pull_reduce]
  apply reduceClass_boundary
  rw [← pull_integralClass, map_smul (integralClass _ _)]
  exact he'

end ScottishThirtyNine.Charts.Thick
end
