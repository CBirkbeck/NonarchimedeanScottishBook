module

public import LocalPerfectoid.Questions.Q02.SecondRoot
public import LocalPerfectoid.Questions.Q02.GaussObstruction

/-!
# Exclude perfectoidness at the second root

The first integral root may be invisible to the coefficient test.
Perfectoidness would allow the test to be applied one level deeper.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry

open TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} {D B C K : Type} [NontriviallyNormedField K]
  [NormedCommRing D] [NormOneClass D] [IsUltrametricDist D] [NormMulClass D]
  [NormedCommRing B] [NormedCommRing C] [NormOneClass C]
  [IsUltrametricDist B] [IsUltrametricDist C] [CompleteSpace D]
  [NormedAlgebra K B] [NormedAlgebra K C] [NormedAlgebra K D] [IsUltrametricDist K]
  {α δ : ℝ} {ιB ιC : Type*}

theorem twice_pow {R : Type*} [Monoid R] {v : ℕ → Rˣ}
    (hp : ∀ n, v (n + 1) ^ p = v n) : ((v 2 : R) ^ p) ^ p = (v 0 : R) := by
  rw [← Units.val_pow_eq_pow_val, show v 2 ^ p = v 1 from hp 1,
    ← Units.val_pow_eq_pow_val, show v 1 ^ p = v 0 from hp 0]

theorem deep_obstruction [Fact p.Prime]
    (H : Radii p ‖(p : D)‖ α δ) (f : B →ₐ[K] D) (g : C →ₐ[K] D)
    [IsTateRing (equaliser f.toRingHom g.toRingHom)]
    [CompleteSpace (equaliser f.toRingHom g.toRingHom)]
    (hub : IsUnit (p : B)) (huc : IsUnit (p : C))
    (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (hg : ∀ x, ‖g x‖ ≤ ‖x‖)
    (d : D) (hd : ‖d‖ = ‖(p : D)‖ ^ 2 * α)
    (lift : ∀ x, ∃ y, boundary f.toRingHom g.toRingHom y = x ∧ ‖y‖ ≤ ‖d‖⁻¹ * ‖x‖)
    (T : Twist p D) (h₁ : ‖T.b 1‖ ≤ ‖(p : D)‖ * α)
    (h₂ : ‖T.b 2‖ ≤ α * δ) (z : D) (nz : ‖z‖ = 1) (hz : (p : D) * T.b 1 = d * z)
    (w : B) (W t : C) (hw : ‖w‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (he : f w = T.w 2) (he' : g W = T.W 2)
    (ht : ‖t‖ ≤ 1) (hte : g ((t ^ p) ^ p) = d * z)
    (P : D →ₗ[K] K) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hPt : ‖P (g t)‖ = ‖g t‖)
    {b : ιB → B} (hBasisB : GaussFamily K b) (hdisc : ∀ j, P (f (b j)) = 0)
    {c : ιC → C} (hBasisC : GaussFamily K c)
    (hann : ∀ j, DegreeTest p P.toAddMonoidHom ‖g t‖ (g (c j))) :
    ¬ IsPerfectoidTateRing p (equaliser f.toRingHom g.toRingHom) := by
  have hp := H.prime
  have hn : 0 < ‖d‖ := by rw [hd]; exact mul_pos (pow_pos H.pos _) (H.pos.trans_le H.ra)
  have hgap : α * δ < ‖g t‖ := by
    apply H.gap (norm_nonneg _)
    rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, hte, norm_mul, nz, mul_one, hd]
  have hPb (x : B) : P (f x) = 0 := by
    have h := hBasisB.bound (P.comp f.toLinearMap).toAddMonoidHom
      (map_smul (P.comp f.toLinearMap)) (fun y ↦ (hP _).trans (hf y)) (le_refl 0)
      (fun j ↦ norm_le_zero_iff.mpr (hdisc j)) x
    rw [zero_mul] at h
    exact norm_le_zero_iff.mp h
  apply not_perfectoid_of_no_root hub huc hb hc hB hC
  refine second_root_obstruction hp hc (fun c ↦ hC c hp.pos) f.toRingHom g.toRingHom
    (r := ‖d‖) ?_ ((w ^ p) ^ p) W t ?_ hW ht ?_ P.toAddMonoidHom hPb ?_ ?_
  · intro x hx
    obtain ⟨y, hy, hyn⟩ := lift x
    exact ⟨y, hy, hyn.trans_lt ((inv_mul_lt_iff₀ hn).mpr (by rwa [mul_one]))⟩
  · rw [hB _ hp.pos, hB _ hp.pos]
    exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hw)
  · change ‖f ((w ^ p) ^ p) - g ((W ^ p) ^ p + (t ^ p) ^ p)‖ < _
    rw [map_add, hte, ← hz, map_pow, map_pow, map_pow, map_pow, he, he',
      twice_pow T.wp, twice_pow T.Wp, ← sub_sub, norm_sub_rev]
    apply (T.carry_bound H h₁ h₂).trans_lt
    rw [← hd]
    exact mul_lt_of_lt_one_right hn H.dsm
  · intro x
    change ‖P (g x)‖ ≤ ‖P (g t)‖ * ‖x‖
    rw [hPt]
    exact hBasisC.bound (P.comp g.toLinearMap).toAddMonoidHom (map_smul (P.comp g.toLinearMap))
      (fun y ↦ (hP _).trans (hg y)) (norm_nonneg _)
      (fun j ↦ (hann j).bound hp.pos hP (H.rd.trans hgap.le)) x
  · change ‖P (g W)‖ < ‖P (g t)‖
    have h := (hP (g W - f w)).trans_lt
      (by rw [he, he']; exact (T.second_dist H h₂).trans_lt hgap : ‖g W - f w‖ < ‖g t‖)
    rw [map_sub, hPb, sub_zero] at h
    rwa [hPt]

end ScottishBook.Question02.Carry
end
end
