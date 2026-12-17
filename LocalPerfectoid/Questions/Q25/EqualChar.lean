module

public import LocalPerfectoid.Questions.Q25.ComponentApprox

/-! # The bounded generic-field test for all finite endomorphisms in characteristic p -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A)
    (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [IsPerfectoidField p K]

include hf in
/-- On a reduced algebra with injective self-map, at each precision a single
iterate works simultaneously for every power-bounded element. -/
theorem reduced_uniform [IsReduced A] (hi : Injective f)
    (H : Condition hA f p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ x, supSeminorm K x ≤ 1 → ∃ z, supSeminorm K ((f ^ m) x - z ^ p) ≤ δ := by
  have := hA.isNoetherianRing
  obtain ⟨k, hk, hs⟩ := fixes f hi
  obtain ⟨m, hm⟩ := component_uniform hA p (f ^ k) (Formal.finite_pow f hf k) hs
    ((Formal.condition_iterate hA f p k hk).mp H) hδ
  exact ⟨k * m, by rw [pow_mul]; exact hm⟩

include hf in
theorem reduced_iff [IsReduced A] (hi : Injective f) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  refine ⟨necessary hA f p hf, fun H ↦ (Geometric.uniform_iff hA f hf p).mpr ?_⟩
  obtain ⟨m, hm⟩ := reduced_uniform hA f hf p hi H (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ⟨1 / 2, by norm_num, fun x hx ↦ ⟨m, by rw [pow_apply]; exact hm x hx⟩⟩

include hf in
/-- The test uses the original canonical reduction. The algebra need not
be reduced and the finite self-map need not be injective. -/
theorem affinoid_iff :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  have := hA.isNoetherianRing
  obtain ⟨n, hn⟩ := stabilizes f
  have := hA.isClosed_ideal (equations f n)
  have := nontrivial f n
  have := reduced f n
  exact of_image hA f hf p n
    (reduced_iff (hA.quotient _) (next f n) (Eventual.finite f n hf) p
      (injective f n hn)).mpr

end ScottishTwentyFive.Eventual.EqualChar
end
