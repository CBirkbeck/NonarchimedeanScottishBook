module

public import LocalPerfectoid.Questions.Q18.FrameSet

/-! # Compatible equivariant retractions onto subgroups -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames

variable {X Y : Type} [Group X] [Group Y]

/-- A left-equivariant choice of the subgroup coordinate on every right
coset, normalized to be the identity on the subgroup itself. -/
structure CosetRetraction (H : Subgroup X) where
  toH : X → H
  equivariant : ∀ (h : H) (x : X), toH (h.val * x) = h * toH x
  fixes : ∀ h : H, toH h.val = h

namespace CosetRetraction
open QuotientGroup

def basic (H : Subgroup X) : CosetRetraction H := by
  let q (x : X) := Quotient.mk (rightRel H) x
  let r (x : X) : H := ⟨x * (q x).out⁻¹, rightRel_apply.mp (Quotient.exact
    (show Quotient.mk (rightRel H) (q x).out = q x from Quotient.out_eq (q x)))⟩
  have hr (h : H) (x : X) : r (h.val * x) = h * r x := by
    have e : q (h.val * x) = q x := by
      symm
      apply Quotient.sound
      apply rightRel_apply.mpr
      rw [mul_inv_cancel_right]
      exact h.property
    apply Subtype.ext
    change h.val * x * (q (h.val * x)).out⁻¹ = h.val * (x * (q x).out⁻¹)
    rw [e, mul_assoc]
  refine ⟨fun x ↦ r x * (r 1)⁻¹, fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [hr, mul_assoc]
  · have e := hr h 1
    rw [mul_one] at e
    rw [e, mul_inv_cancel_right]

private theorem normalized {L M : Type} [Group L] [Group M] (u : L →* M)
    (hu : Function.Surjective u) : ∃ a : M → L, a 1 = 1 ∧ ∀ x, u (a x) = x := by
  choose b hb using hu
  refine ⟨fun m ↦ b m * (b 1)⁻¹, mul_inv_cancel _, fun m ↦ ?_⟩
  rw [map_mul, map_inv, hb, hb, inv_one, mul_one]

/-- To lift a retraction, multiply an arbitrary equivariant retraction
on the right by the lift of its discrepancy. The discrepancy is constant
on each coset, so no homomorphic section of the group extension is needed. -/
theorem step {H : Subgroup X} {K : Subgroup Y} (f : X →* Y)
    (u : H →* K) (hu : Function.Surjective u) (hf : ∀ h : H, f h.val = (u h).val)
    (r : CosetRetraction K) :
    ∃ s : CosetRetraction H, ∀ x, u (s.toH x) = r.toH (f x) := by
  let b := basic H
  obtain ⟨a, ha, hs⟩ := normalized u hu
  let δ (x : X) := (u (b.toH x))⁻¹ * r.toH (f x)
  have hδ (h : H) (x : X) : δ (h.val * x) = δ x := by
    unfold δ
    rw [b.equivariant, map_mul, map_mul, hf, r.equivariant, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
  have h₁ (h : H) : δ h.val = 1 := by
    unfold δ
    rw [hf, r.fixes, b.fixes, inv_mul_cancel]
  refine ⟨⟨fun x ↦ b.toH x * a (δ x), ?_, ?_⟩, ?_⟩
  · intro h x
    rw [b.equivariant, hδ, mul_assoc]
  · intro h
    rw [b.fixes, h₁, ha, mul_one]
  intro x
  change u (b.toH x * a (δ x)) = _
  rw [map_mul, hs]
  exact mul_inv_cancel_left _ _

end CosetRetraction
end ScottishEighteen.Frames
end
