module
public import LocalPerfectoid.Questions.Q20.BoundaryMap

/-! # Gluing bounded sections to prescribed boundary values -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology IsUltrametricDist

variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
  {Z : Type} [NormedCommRing Z]
  {h : ∀ i, ‖(1 : E i)‖ ≤ 1}
  (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i) (θ : Z →+* Corona E h)

/-- The ring of bounded sections matching on adjacent overlaps and
agreeing with a prescribed boundary section at infinity. -/
def glued : Subring (Box E h × Z) where
  carrier := {x | (∀ i, L i (Box.eval i x.1) = R i (Box.eval (i + 1) x.1)) ∧
    Corona.red x.1 = θ x.2}
  zero_mem' := ⟨fun i ↦ by simp, by simp⟩
  one_mem' := ⟨fun i ↦ by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun i ↦ by simp only [Prod.fst_add, map_add, hx i, hy i],
      by simp only [Prod.fst_add, Prod.snd_add, map_add, hx', hy']⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun i ↦ by simp only [Prod.fst_mul, map_mul, hx i, hy i],
      by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, hx', hy']⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨fun i ↦ by simp only [Prod.fst_neg, map_neg, hx i],
      by simp only [Prod.fst_neg, Prod.snd_neg, map_neg, hx']⟩

namespace glued

variable {c : ℝ} (hl : ∀ i x, ‖L i x‖ ≤ ‖x‖) (hr : ∀ i x, ‖R i x‖ ≤ ‖x‖)
  (w : ∀ i, Scale (E i) c) (v : Scale Z c)
  (H : ∀ i, L i ((w i).u : E i) = R i ((w (i + 1)).u : E (i + 1)))
  (H' : Corona.red ((Box.scale h w).u : Box E h) = θ (v.u : Z))

/-- The base unit gives a unit of the glued ring. Only compatibility
of the unit itself needs to be checked. -/
def scale : Scale (glued L R θ) c :=
  let x : glued L R θ := ⟨((Box.scale h w).u, v.u), H, H'⟩
  let y : glued L R θ := ⟨(↑(Box.scale h w).u⁻¹, ↑v.u⁻¹), fun i ↦ by
    change L i (↑(w i).u⁻¹ : E i) = R i (↑(w (i + 1)).u⁻¹ : E (i + 1))
    apply ((w i).u.isUnit.map (L i)).mul_right_inj.mp
    rw [← map_mul, Units.mul_inv, map_one, H, ← map_mul, Units.mul_inv, map_one], by
    change Corona.red (↑(Box.scale h w).u⁻¹ : Box E h) = θ (↑v.u⁻¹ : Z)
    apply ((Box.scale h w).u.isUnit.map Corona.red).mul_right_inj.mp
    rw [← map_mul, Units.mul_inv, map_one, H', ← map_mul, Units.mul_inv, map_one]⟩
  { u := ⟨x, y, Subtype.ext (Prod.ext (Box.scale h w).u.mul_inv v.u.mul_inv),
      Subtype.ext (Prod.ext (Box.scale h w).u.inv_mul v.u.inv_mul)⟩
    small := max_le (Box.scale h w).small v.small
    large := max_le (Box.scale h w).large v.large }

variable [∀ i, IsUltrametricDist (E i)] [IsUltrametricDist Z]

include hl hr in
omit [IsUltrametricDist Z] in
theorem closed (hθ : Continuous θ) :
    IsClosed (glued L R θ : Set (Box E h × Z)) := by
  have hu (i : ℕ) : IsClosed {x : Box E h × Z |
      L i (Box.eval i x.1) = R i (Box.eval (i + 1) x.1)} :=
    isClosed_eq ((contract_continuous _ (hl i)).comp ((Box.eval_continuous i).comp continuous_fst))
      ((contract_continuous _ (hr i)).comp ((Box.eval_continuous (i + 1)).comp continuous_fst))
  have hv : IsClosed {x : Box E h × Z | Corona.red x.1 = θ x.2} :=
    isClosed_eq ((Corona.red_continuous h).comp continuous_fst) (hθ.comp continuous_snd)
  rw [show (glued L R θ : Set (Box E h × Z)) =
    (⋂ i, {x : Box E h × Z | L i (Box.eval i x.1) = R i (Box.eval (i + 1) x.1)}) ∩
      {x | Corona.red x.1 = θ x.2} by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        rfl]
  exact (isClosed_iInter hu).inter hv

include hl hr in
omit [IsUltrametricDist Z] in
theorem complete [∀ i, CompleteSpace (E i)] [CompleteSpace Z] (hθ : Continuous θ) :
    CompleteSpace (glued L R θ) := (closed L R θ hl hr hθ).completeSpace_coe

instance ultra : IsUltrametricDist (glued L R θ) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  exact max_le ((norm_add_le_max x.val.1 y.val.1).trans
    (max_le_max (norm_fst_le x.val) (norm_fst_le y.val)))
    ((norm_add_le_max x.val.2 y.val.2).trans
      (max_le_max (norm_snd_le x.val) (norm_snd_le y.val)))

omit [∀ i, IsUltrametricDist (E i)] [IsUltrametricDist Z] in
theorem pmul (hn : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) (hz : IsPowMul (‖·‖ : Z → ℝ)) :
    IsPowMul (‖·‖ : glued L R θ → ℝ) := by
  intro x n ha
  change max ‖x.val.1 ^ n‖ ‖x.val.2 ^ n‖ = (max ‖x.val.1‖ ‖x.val.2‖) ^ n
  rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  exact congrArg₂ max (Box.pmul h hn _ ha) (hz _ ha)

end glued
end ScottishTwenty.Shell
end
