module
public import LocalPerfectoid.Questions.Q39.LinearCycles

/-! # Entrywise divisibility detects zero at denominator one -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Projection

variable {R α : Type} [CommRing R] {k : ℕ} (f : α → R)

abbrev quotient (k : ℕ) : cycles f 1 (k + 1) →ₗ[R] Level f k 1 :=
  (LinearMap.range (boundaries f 1 k)).mkQ

/-- If a regular d belongs to the list ideal, any cycle with entries
in d^(k+2) already represents zero at level one. -/
theorem small [Fintype α] {d : R} (hd : d ∈ ideal f) (hr : IsLeftRegular d)
    (x : cycles f 1 (k + 1)) (hx : ∀ t, d ^ (k + 2) ∣ x.val t) : quotient f k x = 0 := by
  choose z hz using hx
  let y : Cochains R α (k + 1) := fun t ↦ d ^ (k + 1) * z t
  have he (t) : x.val t = d * y t := by rw [hz, pow_succ', mul_assoc]
  have hy : y ∈ cycles f 1 (k + 1) := by
    refine ⟨⟨(adj_iff _).mpr ?_, fun t ↦ ?_⟩, LinearMap.mem_ker.mpr ?_⟩
    · intro t u h
      obtain ⟨hz', he'⟩ := (adj_iff x.val).mp x.property.1.1 t u h
      exact ⟨fun hu ↦ hr (by dsimp only; rw [← he, hz' hu, mul_zero]),
        hr (by dsimp only; rw [mul_neg, ← he, ← he, he'])⟩
    · rw [Nat.mul_one]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hd _)
    have h : d • y = x.val := funext fun t ↦ (he t).symm
    have hy' := LinearMap.mem_ker.mp x.property.2
    rw [← h, map_smul] at hy'
    funext t
    exact hr ((congrFun hy' t).trans (mul_zero d).symm)
  let v : cycles f 1 (k + 1) := ⟨y, hy⟩
  have hv : x = d • v := Subtype.ext (funext he)
  rw [hv, map_smul]
  simpa using level_annihilator f (π := d) (n := 1) (by simpa using hd) (quotient f k v)

end ScottishThirtyNine.Charts.Projection
end
