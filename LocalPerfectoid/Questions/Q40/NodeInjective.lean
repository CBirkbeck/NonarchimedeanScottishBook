module

public import LocalPerfectoid.Questions.Q40.NodeFinite

/-! The finite power transitions with a unit multiplier are split injections
of modules over the base. -/

@[expose] public section
noncomputable section
namespace ScottishForty.Node

variable {R : Type} [CommRing R] (p : ℕ) (q u : ℕ → R)
    (d : ∀ i : ℕ, q i = u i * q (i + 1) ^ p)

private def adjust (i : ℕ) (hu : IsUnit (u i)) :
    Ring (q (i + 1) ^ p) →ₐ[R] Stage q i :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval
    ![algebraMap R (Stage q i) (↑hu.unit⁻¹ : R) * x (q i), y (q i)]) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have he : (↑hu.unit⁻¹ : R) * q i = q (i + 1) ^ p := by
        rw [d i, ← mul_assoc, show (↑hu.unit⁻¹ : R) * u i = 1 from hu.unit.inv_mul, one_mul]
      simp [equation, mul_assoc, relation, ← map_mul (algebraMap R (Stage q i)), he])

theorem step_split (hp : 0 < p) (i : ℕ) (hu : IsUnit (u i)) :
    ∃ l : Stage q (i + 1) →ₗ[R] Stage q i,
      Function.LeftInverse l (step p q u d i) := by
  let g := adjust p q u d i hu
  have gx : g (x (q (i + 1) ^ p)) = algebraMap R (Stage q i) (↑hu.unit⁻¹ : R) * x (q i) := by
    change MvPolynomial.aeval
      ![algebraMap R (Stage q i) (↑hu.unit⁻¹ : R) * x (q i), y (q i)]
      (MvPolynomial.X 0) = _
    simp
  have gy : g (y (q (i + 1) ^ p)) = y (q i) := by
    change MvPolynomial.aeval
      ![algebraMap R (Stage q i) (↑hu.unit⁻¹ : R) * x (q i), y (q i)]
      (MvPolynomial.X 1) = _
    simp
  let l := g.toLinearMap.comp (retract (q (i + 1)) p)
  refine ⟨l, ?_⟩
  intro z
  induction z using branch_induction with
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]
  | hx n =>
    rw [map_pow, step_x, ← powerMap_x, ← AlgHom.commutes (powerMap (q (i + 1)) p),
      ← map_mul, ← map_pow]
    change g (retract _ p (powerMap _ p _)) = _
    rw [retract_powerMap _ _ hp, map_pow, map_mul, AlgHom.commutes, gx,
      ← mul_assoc, ← map_mul, show u i * (↑hu.unit⁻¹ : R) = 1 from hu.unit.mul_inv, map_one,
      one_mul]
  | hy n =>
    rw [map_pow, step_y, ← powerMap_y, ← map_pow]
    change g (retract _ p (powerMap _ p _)) = _
    rw [retract_powerMap _ _ hp, map_pow, gy]

theorem injective (hp : 0 < p) (hu : ∀ i, IsUnit (u i)) (i j : ℕ) (h : i ≤ j) :
    Function.Injective (transition p q u d i j h) := by
  induction h with
  | refl =>
    unfold transition
    rw [chain_id]
    exact Function.injective_id
  | step h ih =>
    unfold transition
    rw [chain_succ p q u d h]
    obtain ⟨l, hl⟩ := step_split p q u d hp _ (hu _)
    exact hl.injective.comp ih

end ScottishForty.Node
end
