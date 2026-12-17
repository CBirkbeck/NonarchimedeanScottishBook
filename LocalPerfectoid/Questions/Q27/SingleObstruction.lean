module

public import LocalPerfectoid.Questions.Q27.Single
public import LocalPerfectoid.Questions.Q27.Swan

/-! # Transport of the obstruction through a single coordinate

The denominator is a constant unit. Both functions are supported
at the chosen coordinate. Any putative solution in the sequence
algebra violates the bound in that coordinate.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentySeven

variable (K : Type) [NontriviallyNormedField K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)]

local notation "A" => Seq K E

theorem single_obstruction (i : ℕ) (d : K) (hd : d ≠ 0) (hd' : ‖d‖ ≤ 1)
    (y z : E i) (hy : ‖y‖ ≤ 1)
    (hz : z ^ 2 = y * (y - algebraMap K (E i) d) * z) (t : K)
    (hn : ∀ w : E i, ¬ ‖y * w - t • z‖ ≤ ‖d‖) :
    ∃ (D : Aˣ) (Y Z : A), ‖(D : A)‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧
      Z ^ 2 = Y * (Y - D) * Z ∧
      ∀ w : A, ¬ ‖(↑D⁻¹ : A) * (Y * w - algebraMap K A t * Z)‖ ≤ 1 := by
  let D : Aˣ := Units.map (constants K E) (Units.mk0 d hd)
  have hD : (D : A) = constants K E d := rfl
  have hnorm : ‖(D : A)‖ = ‖d‖ := norm_constants K E d
  refine ⟨D, single K E i y, single K E i z, hnorm.trans_le hd',
    (norm_single K E i y).trans_le hy, ?_, ?_⟩
  · apply ext K E _ (by simp)
    intro j
    by_cases h : j = i
    · subst j
      simpa only [hD, map_pow, map_mul, map_sub, eval_constants, eval_single] using hz
    · simp [h]
  · intro w hw
    let v := single K E i y * w - algebraMap K A t * single K E i z
    have h : ‖v‖ ≤ ‖d‖ := by
      calc
        _ = ‖(D : A) * (↑D⁻¹ * v)‖ := by rw [← mul_assoc, Units.mul_inv, one_mul]
        _ ≤ ‖(D : A)‖ * ‖(↑D⁻¹ : A) * v‖ := norm_mul_le _ _
        _ ≤ ‖d‖ := (mul_le_of_le_one_right (norm_nonneg _) hw).trans_eq hnorm
    apply hn (eval K E i w)
    have he : eval K E i (algebraMap K A t) = algebraMap K (E i) t := rfl
    simpa only [v, map_sub, map_mul, eval_single, he,
      Algebra.smul_def] using (eval_le K E i v).trans h

end ScottishTwentySeven
end
