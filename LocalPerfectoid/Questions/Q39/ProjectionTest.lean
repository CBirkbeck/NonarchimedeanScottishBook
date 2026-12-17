module
public import LocalPerfectoid.Questions.Q39.ProjectionSpan
public import LocalPerfectoid.Questions.Q39.FiniteTest
public import LocalPerfectoid.Questions.Q39.PlusCriterion

/-! # A simultaneous denominator-one test by descent from a coherent extension -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Projection
open TauCeti TauCeti.Huber

variable {R : Type} [CommRing R] {π w v : R} {j : ℕ}

/-- A fixed scalar v putting each first level in a finitely generated
submodule suffices to use one list for all cycles, at the cost of v. -/
theorem simultaneous (ht : PointTest π w j)
    (hg : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → R), Admissible f π →
      ∀ k : ℕ, ∃ s : Finset (Level f k 1), ∀ x : Level f k 1, v • x ∈ Submodule.span R
      (s : Set (Level f k 1))) :
    OneTest π (w * v) j := by
  intro α _ _ f hf
  choose s hs using fun i : Fin j ↦ hg f hf (i.val + 1)
  let T := Σ i : Fin j, ↥(s i)
  obtain ⟨κ, hκ, hn, h, hh, he⟩ := (point_iff_finite ..).mp ht f hf (fun t : T ↦ t.1)
    (fun t ↦ t.2.val)
  refine ⟨κ, hκ, hn, h, hh, fun i x ↦ ?_⟩
  let u := w • refineClasses f h (le_refl 1) (i.val + 1)
  have hu : Submodule.span R (s i : Set (Level f (i.val + 1) 1)) ≤ LinearMap.ker u := by
    apply Submodule.span_le.mpr
    intro y hy
    exact LinearMap.mem_ker.mpr (he ⟨i, y, hy⟩)
  rw [mul_smul, ← map_smul]
  exact LinearMap.mem_ker.mp (hu (hs i x))

section Units

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {D : Subring B} {t : D} (ho : IsOpen (D : Set B)) (ht : IsPseudoUniformizer (t : B))

include ho ht in
theorem equations_unit (j : ℕ) :
    Change.UnitEquations D j ↔ ∃ w : D, IsUnit (w : B) ∧ OneTest t w j := by
  unfold Change.UnitEquations
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [← equations_iff]
  constructor
  · intro h α _ _ f hf
    obtain ⟨β, hb, hn, g, hg, he⟩ := h f ((Change.adm_iff ho ht f).mp hf)
    exact ⟨β, hb, hn, g, (Change.adm_iff ho ht g).mpr hg, he⟩
  intro h α _ _ f hf
  obtain ⟨β, hb, hn, g, hg, he⟩ := h f ((Change.adm_iff ho ht f).mpr hf)
  exact ⟨β, hb, hn, g, (Change.adm_iff ho ht g).mp hg, he⟩

include ho ht in
theorem iff_equations {S : Type} [CommRing S] [Algebra D S] [IsCoherentRing S]
    (L : S →ₗ[D] D) (hu : IsUnit ((L 1 : D) : B))
    (hL : ∀ (F : Finset S) (d : D), IsUnit (d : B) →
      ∃ (ι : Type) (_ : Fintype ι) (P Q : ι → S →ₗ[D] D),
        ∀ (a z : S), z ∈ F → d ∣ L (a * z) - ∑ i, P i a * Q i z)
    (j : ℕ) : Change.UnitTest D j ↔ Change.UnitEquations D j := by
  rw [equations_unit ho ht]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w * L 1, hw.mul hu, simultaneous ((Change.test_iff ho ht w j).mp h) ?_⟩
    intro α _ _ f hf k
    obtain ⟨n, hn⟩ := hf
    have htn : IsUnit ((t ^ n : D) : B) := by rw [Subring.coe_pow]; exact ht.isUnit.pow _
    have hr : IsLeftRegular (t ^ n) := by
      intro a b hab
      exact Subtype.ext (htn.mul_left_cancel (congrArg D.subtype hab))
    exact finite_span f hn hr k L fun F ↦ hL F _ (by rw [Subring.coe_pow]; exact htn.pow _)
  rintro ⟨w, hw, h⟩
  exact ⟨w, hw, (Change.test_iff ho ht w j).mpr (one_implies_point h)⟩

end Units
end ScottishThirtyNine.Charts.Projection
end
