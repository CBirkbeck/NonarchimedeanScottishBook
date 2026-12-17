module

public import LocalPerfectoid.Questions.Q25.UnitBasis

/-! # Bounded coordinate maps of an orthonormal basis -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Module

variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [Module.Finite F E]

local notation "I" => Fin (Module.finrank F E)

theorem unit_coordinates (h : UnitBasis F E) :
    ∃ (e : I → E) (c : I → E →ₗ[F] F), (∀ i, ‖e i‖ = 1) ∧
      (∀ i x, ‖c i x‖ ≤ ‖x‖) ∧ (∀ a : I → F, ∀ i, c i (∑ j, a j • e j) = a i) ∧
      (∀ x : E, ∑ j, c j x • e j = x) := by
  obtain ⟨e, he, h⟩ := h
  have hi : LinearIndependent F e := by
    refine Fintype.linearIndependent_iff.mpr (fun a ha i ↦ ?_)
    have h' := h a i
    rw [ha, norm_zero] at h'
    exact norm_eq_zero.mp (le_antisymm h' (norm_nonneg _))
  have : Nonempty I := Fin.pos_iff_nonempty.mp finrank_pos
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hb (a : I → F) : b.equivFun.symm a = ∑ j, a j • e j := by
    simp only [b, Basis.equivFun_symm_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  have H (x : E) : ∑ j, b.equivFun x j • e j = x :=
    (hb _).symm.trans (b.equivFun.symm_apply_apply x)
  refine ⟨e, fun i ↦ (LinearMap.proj i).comp b.equivFun.toLinearMap, he, ?_, ?_, H⟩
  · intro i x
    change ‖b.equivFun x i‖ ≤ ‖x‖
    simpa only [H] using h (b.equivFun x) i
  · intro a i
    change b.equivFun _ i = _
    rw [← hb, b.equivFun.apply_symm_apply]

end ScottishTwentyFive.Eventual.Stable
end
