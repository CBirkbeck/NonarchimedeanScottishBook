module
public import LocalPerfectoid.Questions.Q15.Closed

/-! # From closed rows to finitely generated kernels -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

variable {A V : Type} [CommRing A] [CommRing V] {n : ℕ}
    (π : A) (f : (Fin n → A) →ₗ[A] A) (φ : A →+* V) [RingHomSurjective φ]
    (hr : π ∈ nonZeroDivisors A) (hφ : ∀ x, φ x = 0 ↔ π ∣ x)

include hr hφ

/-- Every first digit lifting separately to all finite depths lifts to an exact solution. -/
theorem exact_image (hc : near π f ≤ f.range) :
    f.ker.map (red φ n) = ⨅ i, layers φ π f i := by
  have hp : φ π = 0 := (hφ π).mpr dvd_rfl
  ext x
  rw [Submodule.mem_map, Submodule.mem_iInf]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact (mem_layers φ π f i _).mpr ⟨y, by rw [LinearMap.mem_ker.mp hy]; exact dvd_zero _, rfl⟩
  intro hx
  obtain ⟨u, hu, rfl⟩ := (mem_layers φ π f 0 _).mp (hx 0)
  rw [pow_one] at hu
  obtain ⟨a, ha⟩ := hu
  have h : a ∈ near π f := by
    apply (mem_near π f _).mpr
    intro i
    obtain ⟨z, ⟨c, hc⟩, he⟩ := (mem_layers φ π f (i + 1) _).mp (hx (i + 1))
    obtain ⟨w, hw⟩ := red_zero hφ (show red φ n (u - z) = 0 by rw [map_sub, he, sub_self])
    refine ⟨w, c, (mul_cancel_left_mem_nonZeroDivisors hr).mp ?_⟩
    have h' := congrArg f hw
    rw [map_sub, ha, map_smul, smul_eq_mul] at h'
    rw [mul_sub, ← h', sub_sub_cancel, hc, pow_succ', mul_assoc]
  obtain ⟨v, rfl⟩ := hc h
  refine ⟨u - π • v, LinearMap.mem_ker.mpr ?_, ?_⟩
  · rw [map_sub, ha, map_smul, smul_eq_mul, sub_self]
  rw [map_sub, map_smulₛₗ, hp, zero_smul, sub_zero]

theorem ker_fg [IsAdicComplete (Ideal.span {π}) A] (h : (f.ker.map (red φ n)).FG) :
    f.ker.FG := by
  obtain ⟨m, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  have hl (i : Fin m) : ∃ y ∈ f.ker, red φ n y = w i := by
    apply Submodule.mem_map.mp
    rw [← hw]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose y hy he using hl
  let g := Fintype.linearCombination A y
  have hg : g.range ≤ f.ker :=
    (Fintype.range_linearCombination A y).le.trans
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hy))
  have hn : f.ker ≤ g.range := by
    apply surject_sub π f.ker g (fun z ↦ hg (LinearMap.mem_range_self g z))
    intro a ha
    have hu : red φ n a ∈ (Fintype.linearCombination V w).range := by
      rw [Fintype.range_linearCombination, hw]
      exact Submodule.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨u, hu⟩ := hu
    obtain ⟨z, rfl⟩ := red_surj (φ := φ) m u
    have hh : red φ n (g z) = red φ n a := by
      rw [← hu]
      simp only [g, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smulₛₗ, he]; rfl
    obtain ⟨b, hb⟩ := red_zero hφ (show red φ n (a - g z) = 0 by rw [map_sub, hh, sub_self])
    refine ⟨z, b, LinearMap.mem_ker.mpr ?_, hb⟩
    have hh' := LinearMap.mem_ker.mp (f.ker.sub_mem ha (hg (LinearMap.mem_range_self g z)))
    rw [hb, map_smul, smul_eq_mul] at hh'
    exact (mul_cancel_left_mem_nonZeroDivisors hr).mp (hh'.trans (mul_zero π).symm)
  exact (Submodule.fg_iff_exists_fin_linearMap _ _).mpr ⟨m, g, le_antisymm hg hn⟩

end ScottishFifteen
end
