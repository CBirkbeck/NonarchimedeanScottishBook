module

public import LocalPerfectoid.Questions.Q02.DeepEstimate

/-!
# The two estimates for the actual twisted coordinates

They give a common lifting constant on the overlap and an upper bound
for the contribution of the second root to the test coefficient.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry

open Filter Topology IsUltrametricDist LocalPerfectoid.Mixed

variable {p : ℕ} {D : Type*} [NormedCommRing D] [NormOneClass D]
  [IsUltrametricDist D] [NormMulClass D] [CompleteSpace D] {α δ : ℝ}

namespace Twist
variable (T : Twist p D)

omit [CompleteSpace D] in
theorem second_dist (H : Radii p ‖(p : D)‖ α δ) (h₂ : ‖T.b 2‖ ≤ α * δ) :
    ‖(T.W 2 : D) - (T.w 2 : D)‖ ≤ α * δ := by
  have h := triangle ((T.err 2).trans H.rd)
    (z := (1 : D)) (by rw [sub_right_comm, sub_self, zero_sub, norm_neg,
      correction_norm p T.wn]; exact h₂)
  rwa [← Units.mul_inv (T.w 2), ← sub_mul, norm_mul, unit_inv_norm (T.wn 2), mul_one] at h

theorem carry_bound (H : Radii p ‖(p : D)‖ α δ)
    (h₁ : ‖T.b 1‖ ≤ ‖(p : D)‖ * α) (h₂ : ‖T.b 2‖ ≤ α * δ) :
    ‖(p : D) * T.b 1 - ((T.w 0 : D) - (T.W 0 : D))‖ ≤ ‖(p : D)‖ ^ 2 * α * δ := by
  let a := correction p T.w T.b
  obtain ⟨q, hl, hq⟩ := deep_tower H (a := a)
    (fun n ↦ (correction_norm p T.wn _ _).trans_le (T.bn n).le)
    (correction_pow T.wp T.bp)
    ((correction_norm p T.wn _ _).trans_le h₁) ((correction_norm p T.wn _ _).trans_le h₂)
  have he := tendsto_nhds_unique (T.lim 0) ((hl 0).const_mul (T.w 0 : D))
  have hb : (T.w 0 : D) * a 1 = T.b 1 := by
    rw [← T.wp 0, Units.val_pow_eq_pow_val]
    unfold a correction
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [he, show (p : D) * T.b 1 - ((T.w 0 : D) - T.w 0 * q 0) =
    (T.w 0 : D) * (q 0 - (1 - (p : D) * a 1)) by rw [← hb]; ring,
    norm_mul, T.wn, one_mul]
  exact hq

end Twist

variable {K ι B C : Type*} [NontriviallyNormedField K] [NormedCommRing B]
  [NormedCommRing C] [CompleteSpace B]
  [CompleteSpace C] [IsUltrametricDist B] [IsUltrametricDist C]
  [NormedSpace K B] [NormedSpace K C] [NormedSpace K D] [SMulCommClass K D D]

theorem deep_split (H : Radii p ‖(p : D)‖ α δ) {f : B →+* D} {g : C →+* D}
    (hf : Continuous f) (hg : Continuous g)
    (hfK : ∀ (a : K) (x : B), f (a • x) = a • f x)
    (hgK : ∀ (a : K) (x : C), g (a • x) = a • g x)
    {z : ι → D} (hz : GaussFamily K z)
    (c : D) (hu : IsUnit c) (hc : ‖c‖ = ‖(p : D)‖ ^ 2 * α)
    (T : ι → Twist p D) (h₁ : ∀ i, ‖(T i).b 1‖ ≤ ‖(p : D)‖ * α)
    (h₂ : ∀ i, ‖(T i).b 2‖ ≤ α * δ) (hb : ∀ i, (p : D) * (T i).b 1 = c * z i)
    (w : ι → B) (W : ι → C) (hw : ∀ i, ‖w i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1)
    (he : ∀ i, f (w i) = (T i).w 0) (he' : ∀ i, g (W i) = (T i).W 0)
    (x : D) : ∃ y, boundary f g y = x ∧ ‖y‖ ≤ ‖c‖⁻¹ * ‖x‖ := by
  let := ultra_prod (B := B) (C := C)
  have hd : Continuous (boundary f g) := (hf.comp continuous_fst).sub (hg.comp continuous_snd)
  have hk (a : K) (v : B × C) : boundary f g (a • v) = a • boundary f g v := by
    change f (a • v.1) - g (a • v.2) = a • (f v.1 - g v.2)
    rw [hfK, hgK, smul_sub]
  have h := lift_of_monomials (boundary f g) hd hk hu.unit
    (fun a t ↦ mul_smul_comm a _ t) (H.pos.trans_le (H.ra.trans H.ad)) H.dsm hz
  rw [IsUnit.unit_spec] at h
  apply h _ x
  intro i
  refine ⟨(w i, W i), max_le (hw i) (hW i), ?_⟩
  change ‖c * z i - (f (w i) - g (W i))‖ ≤ _
  rw [← hb, he, he', hc]
  exact (T i).carry_bound H (h₁ i) (h₂ i)

end ScottishBook.Question02.Carry
end
end
