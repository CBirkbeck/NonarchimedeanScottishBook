module
public import LocalPerfectoid.Questions.Q15.Pivot
public import LocalPerfectoid.Questions.Q15.Surject

/-! # Closed image from bounded chains of congruence kernels

Take a separately solvable approximation at each depth. Their possible
first digits are nested affine cosets in a single bounded chain. A common
digit leaves a residual problem of exactly the same kind after division
by π. Adic lifting gives an exact solution.
-/

@[expose] public section
noncomputable section
namespace ScottishFifteen

variable {A V : Type} [CommRing A] [CommRing V] {n : ℕ}
    (π : A) (f : (Fin n → A) →ₗ[A] A)

/-- The adic closure of the range of the row. -/
def near : Submodule A A :=
  ⨅ i : ℕ, f.range ⊔ (Ideal.span {π ^ (i + 1)} : Submodule A A)

theorem mem_near (a : A) :
    a ∈ near π f ↔ ∀ i : ℕ, ∃ x, π ^ (i + 1) ∣ a - f x := by
  rw [near, Submodule.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩
    exact ⟨x, by rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.mp hy⟩
  rintro ⟨x, hx⟩
  exact ⟨f x, ⟨x, rfl⟩, a - f x, Ideal.mem_span_singleton.mpr hx, add_sub_cancel _ _⟩

variable (φ : A →+* V) [RingHomSurjective φ] (hr : π ∈ nonZeroDivisors A)
    (hφ : ∀ x, φ x = 0 ↔ π ∣ x)
    (hc : ∀ b : ℕ → (Fin n → V), (∀ i j, i ≤ j → b j - b i ∈ layers φ π f i) →
      ∃ x : Fin n → V, ∀ i, x - b i ∈ layers φ π f i)

include hr hφ hc

theorem common_digit (a : A) (ha : a ∈ near π f) :
    ∃ x, ∃ y ∈ near π f, a - f x = π • y := by
  choose u hu using (mem_near π f a).mp ha
  obtain ⟨v, hv⟩ := hc (fun i ↦ red φ n (u i)) (by
    intro i j hij
    refine (mem_layers φ π f i _).mpr ⟨u j - u i, ?_, map_sub _ _ _⟩
    have hj := (pow_dvd_pow π (Nat.add_le_add_right hij 1)).trans (hu j)
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (hu i) hj)
  obtain ⟨x, rfl⟩ := red_surj (φ := φ) n v
  have hx (i : ℕ) : ∃ w, π ^ (i + 1) ∣ a - f x - π * f w := by
    obtain ⟨z, hz, he⟩ := (mem_layers φ π f i _).mp (hv i)
    have h : red φ n (x - u i - z) = 0 := by rw [map_sub, map_sub, he, sub_self]
    obtain ⟨w, hw⟩ := red_zero hφ h
    refine ⟨-w, ?_⟩
    have he' := congrArg f hw
    rw [map_sub, map_sub, map_smul, smul_eq_mul] at he'
    rw [map_neg, mul_neg, ← he', sub_neg_eq_add]
    convert dvd_sub (hu i) hz using 1
    abel
  obtain ⟨w, hw⟩ := hx 0
  have hh : π ∣ a - f x := by
    rw [pow_one] at hw
    simpa only [sub_add_cancel] using dvd_add hw (dvd_mul_right π (f w))
  obtain ⟨y, hy⟩ := hh
  refine ⟨x, y, (mem_near π f y).mpr ?_, hy⟩
  intro i
  obtain ⟨z, c, hz⟩ := hx (i + 1)
  rw [hy, ← mul_sub, pow_succ', mul_assoc] at hz
  exact ⟨z, c, (mul_cancel_left_mem_nonZeroDivisors hr).mp hz⟩

theorem closed_row [IsAdicComplete (Ideal.span {π}) A] : near π f ≤ f.range := by
  apply surject_sub π _ f _ (common_digit π f φ hr hφ hc)
  intro x
  exact (mem_near π f _).mpr fun i ↦ ⟨x, by rw [sub_self]; exact dvd_zero _⟩

end ScottishFifteen
end
