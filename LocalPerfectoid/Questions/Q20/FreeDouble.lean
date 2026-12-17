module
public import LocalPerfectoid.Questions.Q20.Double

/-! # The double along a regular element is free of rank two -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double
open Function

variable {A : Type} [CommRing A]

/-- The basis is the unit and the pair (d,0). -/
theorem rank_two {d : A} (hd : ∀ x : A, x * d = 0 → x = 0) :
    Nonempty ((A × A) ≃ₗ[A] ring A (Ideal.span {d})) := by
  let C := ring A (Ideal.span {d})
  let b : C := ⟨(d, 0), (mem A _).mpr (by simp)⟩
  let f : (A × A) →ₗ[A] C :=
    (LinearMap.fst A A A).smulRight (1 : C) + (LinearMap.snd A A A).smulRight b
  have h₁ (x : A × A) : (f x).val.1 = x.1 + x.2 * d := by
    change x.1 * 1 + x.2 * d = _
    rw [mul_one]
  have h₂ (x : A × A) : (f x).val.2 = x.1 := by
    change x.1 * 1 + x.2 * 0 = _
    simp
  refine ⟨LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr ?_, ?_⟩⟩
  · intro x hx
    have h : x.1 = 0 := (h₂ x).symm.trans (congrArg (fun z : C ↦ z.val.2) hx)
    refine Prod.ext h (hd _ ?_)
    have h' := h₁ x
    rw [hx, h, zero_add] at h'
    exact h'.symm
  · intro x
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ((mem A _).mp x.property)
    refine ⟨(x.val.2, a), Subtype.ext (Prod.ext ?_ (h₂ _))⟩
    rw [h₁]
    change x.val.2 + a * d = _
    rw [mul_comm a, ← ha, add_sub_cancel]

end ScottishTwenty.Ordinary.Double
end
