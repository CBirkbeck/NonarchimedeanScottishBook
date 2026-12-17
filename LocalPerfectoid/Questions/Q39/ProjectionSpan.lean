module
public import LocalPerfectoid.Questions.Q39.SmallCycles

/-! # Descent of finite generation up to a fixed scalar -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Projection

variable {R S α : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype α]
    (f : α → R) {k : ℕ} {d : R} (hd : d ∈ ideal f) (hr : IsLeftRegular d)

omit [Fintype α] in
private theorem scalar (L : S →ₗ[R] R) (x : cycles f 1 (k + 1)) :
    project f L ⟨_, extend (S := S) f x⟩ = L 1 • x := by
  apply Subtype.ext
  funext t
  change L (algebraMap R S (x.val t)) = L 1 * x.val t
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_one]

include hd hr in
private theorem expansion (L : S →ₗ[R] R) (z : cycles (algebraMap R S ∘ f) 1 (k + 1))
    {ι : Type} [Fintype ι] (P Q : ι → S →ₗ[R] R) (a : S)
    (h : ∀ t, d ^ (k + 2) ∣ L (a * z.val t) - ∑ i, P i a * Q i (z.val t)) :
    quotient f k (project f L (a • z)) =
      ∑ i, P i a • quotient f k (project f (Q i) z) := by
  simp only [← map_smul, ← map_sum]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply small f hd hr
  intro t
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact h t

include hd hr in
/-- Coherent extension and a pairing approximable at any finite set imply
finite generation up to the single scalar L(1), independent of f and k. -/
theorem finite_span [TauCeti.IsCoherentRing S] (k : ℕ) (L : S →ₗ[R] R)
    (hL : ∀ F : Finset S, ∃ (ι : Type) (_ : Fintype ι) (P Q : ι → S →ₗ[R] R),
      ∀ a : S, ∀ z ∈ F, d ^ (k + 2) ∣ L (a * z) - ∑ i, P i a * Q i z) :
    ∃ s : Finset (Level f k 1), ∀ x, L 1 • x ∈ Submodule.span R (s : Set (Level f k 1)) := by
  classical
  have := cycles_coherent (algebraMap R S ∘ f) 1 (k + 1)
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := S) (M := cycles (algebraMap R S ∘ f) 1
    (k + 1))
  let u (p : Fin n × (Fin (k + 1) → α)) := (z p.1).val p.2
  obtain ⟨ι, hi, P, Q, hPQ⟩ := hL (Finset.univ.image u)
  let v (p : Fin n × ι) := quotient f k (project f (Q p.2) (z p.1))
  refine ⟨Finset.univ.image v, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (LinearMap.range (boundaries f 1 k)).mkQ_surjective x
  have hy : (⟨_, extend (S := S) f y⟩ : cycles (algebraMap R S ∘ f) 1 (k + 1)) ∈
      Submodule.span S (Set.range z) := by rw [hz]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hy
  change L 1 • quotient f k y ∈ _
  rw [← map_smul, ← scalar f L y, ← hc, map_sum, map_sum]
  apply Submodule.sum_mem
  intro b _
  rw [expansion f hd hr L (z b) P Q (c b)
    (fun t ↦ hPQ _ _ (Finset.mem_image.mpr ⟨(b, t), Finset.mem_univ _, rfl⟩))]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Finset.mem_image.mpr ⟨(b, i), Finset.mem_univ _, rfl⟩))

end ScottishThirtyNine.Charts.Projection
end
