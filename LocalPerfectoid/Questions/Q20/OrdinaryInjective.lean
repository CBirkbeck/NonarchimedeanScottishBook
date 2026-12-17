module
public import LocalPerfectoid.Questions.Q20.BoundedConductor

/-! # Separation of the uniform topology on a finite reduced algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Filter Topology

variable {B : Type} [CommRing B]

private def kills (x : B) : Ideal B where
  carrier := {y | y * x = 0}
  zero_mem' := zero_mul _
  add_mem' {y z} hy hz := (add_mul y z x).trans (by rw [hy, hz, zero_add])
  smul_mem' a y hy := show (a * y) * x = 0 by rw [mul_assoc, hy, mul_zero]

private lemma cancel [IsReduced B] {x y : B} (h : y * x ∈ kills x) : y ∈ kills x := by
  apply (isReduced_iff_pow_one_lt 2 (by decide)).mp inferInstance (y * x)
  change y * x * x = 0 at h
  rw [sq, mul_left_comm, h, mul_zero]

private lemma radical_kills [IsReduced B] (x : B) : (kills x).IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr
  intro y hy
  change y ^ 2 * x = 0 at hy
  change y * x = 0
  apply (isReduced_iff_pow_one_lt 2 (by decide)).mp inferInstance
  rw [mul_pow, sq x, ← mul_assoc, hy, zero_mul]

variable (p : ℕ) [hp : Fact p.Prime]
    {A E : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B] [T2Space B]
    [Algebra A B] [Module.Finite A B] [IsReduced B]
    [CommRing E] [TopologicalSpace E]

include p in
/-- A map realizing the uniform lattice topology as a pullback
is injective. The finite topology is Hausdorff by hypothesis. -/
theorem faithful (hc : Continuous (algebraMap A B))
    {w : powerBoundedSubring A} (hw : IsPseudoUniformizer (w : A))
    (f : B →+* E)
    (hb : ((𝓝 (0 : E)).comap f).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd (parameter B w) B n : Set B))) : Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  have hJ : kills x ≠ ⊤ := fun h ↦ hn (by
    have h₁ : (1 : B) * x = 0 := show (1 : B) ∈ kills x by rw [h]; trivial
    simpa using h₁)
  have hclosed : IsClosed ((kills x) : Set B) :=
    isClosed_eq (continuous_id.mul continuous_const) continuous_const
  obtain ⟨s, hs, hL⟩ := quotient_tendsto p hc (kills x) hclosed (radical_kills x) hJ hw hb
  have hconst : Tendsto (fun _ : ℕ ↦ x) atTop ((𝓝 (0 : E)).comap f) := by
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, hx] using
      (tendsto_const_nhds (x := (0 : E)) (f := (atTop : Filter ℕ)))
  have he : Ideal.Quotient.mk (kills x) (algebraMap A B s * x) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hL.comp hconst)
  exact hs (cancel (Ideal.Quotient.eq_zero_iff_mem.mp he))

end ScottishTwenty.Ordinary
end
