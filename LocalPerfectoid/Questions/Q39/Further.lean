module

public import LocalPerfectoid.Questions.Q39.Criterion

/-! # Persistence of vanishing under further product refinements -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)
variable {γ : Type*} (h : β → R) (g : γ → R)

/-- Enlarge an auxiliary list by another factor. The index map need not
preserve any particular ordering of the pairs. -/
theorem enlarge {r : ℕ} (hmr : m ≤ r) (p : γ → β) (u : γ → R) (J : Ideal R)
    (hg : ∀ c, g c = h (p c) * u c) (hu : ∀ c, u c ∈ J)
    (hi : ideal g = ideal h * J) (x : Level f k m)
    (hx : refineClasses f h hmr k x = 0) : refineClasses f g hmr k x = 0 := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundaries f m k)).mkQ_surjective x
  rw [Submodule.mkQ_apply, refineClasses, Submodule.mapQ_apply,
    Submodule.Quotient.mk_eq_zero] at hx ⊢
  obtain ⟨y, he⟩ := hx
  let q (a : α × γ) := (a.1, p a.2)
  let v (a : α × γ) := u a.2 ^ r
  refine ⟨⟨pull q v k y.val, y.property.1.pullback _ _, ?_⟩, Subtype.ext ?_⟩
  · intro t
    have hi' : ideal (combine f g) = ideal (combine f h) * J := by
      unfold ideal at hi ⊢
      rw [span_combine, span_combine, hi, mul_assoc]
    rw [pull_apply, show Ideal.span (Set.range (combine f g)) = _ from hi', mul_pow,
      mul_comm (∏ i, v (t i))]
    apply Ideal.mul_mem_mul (y.property.2 _)
    have hp : (∏ i, u (t i).2) ∈ J ^ k := by
      simpa using Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin k ↦ J)
        (x := fun i ↦ u (t i).2) (fun _ _ ↦ hu _)
    simp only [v, Finset.prod_pow, pow_mul]
    exact Ideal.pow_mem_pow hp r
  · have hq (a : α × γ) :
        combine f g a ^ r = combine f h (q a) ^ r * v a := by
      simp only [combine, q, v, hg, ← mul_assoc, mul_pow]
    have hy : differential (fun a ↦ combine f h a ^ r) k y.val =
        productPull f h m r (k + 1) z.val := congrArg Subtype.val he
    change differential (fun a ↦ combine f g a ^ r) k (pull q v k y.val) =
      productPull f g m r _ z.val
    rw [differential_pull q v (fun a ↦ combine f h a ^ r) (fun a ↦ combine f g a ^ r) hq, hy]
    funext t
    simp only [productPull, pull_apply, v, q, hg, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib]
    rw [← mul_assoc, mul_comm (_ : R) (_ * _)]
    simp only [mul_assoc]
    rfl

variable [Finite α] [Finite β] [Finite γ]

theorem further (p : γ → β) (u : γ → R) (J : Ideal R)
    (hg : ∀ c, g c = h (p c) * u c) (hu : ∀ c, u c ∈ J)
    (hi : ideal g = ideal h * J) (x : H f k)
    (hx : restrictClasses f h k x = 0) : restrictClasses f g k x = 0 := by
  obtain ⟨a, rfl⟩ := (comparison_bijective f k).2 x
  obtain ⟨m, z, rfl⟩ := Module.DirectLimit.exists_of a
  rw [comparison, Module.DirectLimit.lift_of, point_iff] at hx ⊢
  obtain ⟨r, hr, he⟩ := hx
  exact ⟨r, hr, enlarge f h g hr p u J hg hu hi z he⟩

theorem further_left (x : H f k) (hx : restrictClasses f h k x = 0) :
    restrictClasses f (combine h g) k x = 0 :=
  further f h _ Prod.fst (fun a ↦ g a.2) (ideal g) (fun _ ↦ rfl)
    (fun a ↦ Ideal.subset_span ⟨a.2, rfl⟩) (span_combine h g) x hx

theorem further_right (x : H f k) (hx : restrictClasses f g k x = 0) :
    restrictClasses f (combine h g) k x = 0 :=
  further f g _ Prod.snd (fun a ↦ h a.1) (ideal h) (fun _ ↦ mul_comm _ _)
    (fun a ↦ Ideal.subset_span ⟨a.1, rfl⟩) ((span_combine h g).trans (mul_comm _ _)) x hx

end ScottishThirtyNine.Charts
end
