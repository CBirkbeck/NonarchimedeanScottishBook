module

public import LocalPerfectoid.Questions.Q33.Laurent

/-! # Projection from the completed Laurent extension to a complete summand -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open UniformSpace

variable {A D : Type} [NormedCommRing A] [CompleteSpace A]
  [NormedCommRing D] [IsUltrametricDist D]
  (f : A →+* D) (l : D →+ A)
  (lf : ∀ a, l (f a) = a) (ll : ∀ a b, l (f a * b) = a * l b)
  (hl : ∀ b, ‖l b‖ ≤ ‖b‖)

include lf ll hl in
theorem projection :
    ∃ r : B D →+ A, r 1 = 1 ∧ (∀ a b, r (c (f a) * b) = a * r b) ∧
      ∀ b, ‖r b‖ ≤ ‖b‖ := by
  have cl : Continuous l := AddMonoidHomClass.continuous_of_bound l 1
    (fun b ↦ (one_mul ‖b‖).symm ▸ hl b)
  let g := l.extension cl
  have cg : Continuous g := AddMonoidHom.continuous_extension _ _
  have ge : ∀ b : D, g (b : Completion D) = l b :=
    fun b ↦ AddMonoidHom.extension_coe _ _ b
  have gm (a : A) (y : Completion D) : g ((↑(f a) : Completion D) * y) = a * g y := by
    refine Completion.induction_on y
      (isClosed_eq (cg.comp (continuous_const.mul continuous_id)) (continuous_const.mul cg)) ?_
    intro b
    rw [← Completion.coe_mul, ge, ge, ll]
  have gn (y : Completion D) : ‖g y‖ ≤ ‖y‖ := by
    refine Completion.induction_on y (isClosed_le cg.norm continuous_norm) ?_
    intro b
    rw [ge, Completion.norm_coe]
    exact hl b
  refine ⟨g.comp projectB, ?_, ?_, fun b ↦ (gn _).trans (norm_projectB b)⟩
  · change g (projectB (1 : B D)) = 1
    rw [← map_one (c (A := D)), ← map_one f]
    rw [projectB_c, ge, lf]
  · intro a b
    rw [AddMonoidHom.comp_apply, projectB_mul, gm]
    rfl

end ScottishThirtyThree.Laurent
end
