module
public import LocalPerfectoid.Questions.Q39.IdempotentWords

/-! # The component on which the list ideal contains the projector -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic.Component

variable {R α β : Type} [CommRing R] [Fintype α] [Fintype β] {k : ℕ}
  {g : α → R} {h : β → R}

/-- The class on this component is already zero at denominator one.
The proof uses insertion in the complex of integral alternating arrays. -/
theorem boundary (e w : R) (he : e ∈ ideal (combine g h))
    {x : Cochains R α (k + 2)} (hx : Entries g x) (hd : differential g _ x = 0) :
    ∃ y : Cochains R (α × β) (k + 1), Entries (combine g h) y ∧
      ∀ t, differential (combine g h) _ y t =
        e * w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t)) := by
  have hzero : ∀ z, (e * w) • refineClasses g h (le_refl 1) (k + 1) z = 0 := by
    intro z
    rw [mul_smul]
    simpa using level_annihilator (combine g h) (π := e) (n := 1) (by simpa using he)
      (w • refineClasses g h (le_refl 1) (k + 1) z)
  rw [refinement_equations] at hzero
  simp only [entries_iff, pow_one] at hzero
  obtain ⟨y, hy, heq⟩ := hzero x hx hd
  refine ⟨y, hy, fun t ↦ ?_⟩
  rw [heq]
  simp [productPull, pull_apply]

/-- Add the primitive on the complementary component. -/
theorem restore (e w : R) (he : e ∈ ideal (combine g h))
    {x : Cochains R α (k + 2)} (hx : Entries g x) (hd : differential g _ x = 0)
    {y : Cochains R (α × β) (k + 1)} (hy : Entries (combine g h) y)
    (heq : ∀ t, differential (combine g h) _ y t =
      (1 - e) * w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t))) :
    ∃ z : Cochains R (α × β) (k + 1), Entries (combine g h) z ∧
      ∀ t, differential (combine g h) _ z t =
        w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t)) := by
  obtain ⟨z, hz, he'⟩ := boundary (g := g) (h := h) e w he hx hd
  refine ⟨y + z, (entries_iff _ _).mp ((terms _ _ _).add_mem
    ((entries_iff _ _).mpr hy) ((entries_iff _ _).mpr hz)), fun t ↦ ?_⟩
  rw [map_add, Pi.add_apply, heq, he', ← add_mul, ← add_mul, sub_add_cancel, one_mul]

end ScottishThirtyNine.Charts.Intrinsic.Component
end
