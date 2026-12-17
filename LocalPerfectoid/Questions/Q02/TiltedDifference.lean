module

public import LocalPerfectoid.Questions.Q02.GaussObstruction
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The tilted difference is not open

Rather than construct the infinite series in §3, test a putative bounded
lift on the unit monomials u⁻¹vⁿ. Their coefficient bounds on the annulus
tend to zero. The open mapping theorem then excludes surjectivity. No
assumption on the untilted splitting constant is used.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry

open Filter Topology

variable {K B C D F : Type*} [NontriviallyNormedField K]
  [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [NormedSpace K B] [NormedSpace K C] [NormedSpace K D] {f : B →+* D} {g : C →+* D}

omit [NormedSpace K B] [NormedSpace K C] [NormedSpace K D] in
theorem dense_boundary (f : B →+* D) (hg : DenseRange g) :
    DenseRange (boundary f g) := by
  intro x
  apply closure_mono _ (hg x)
  rintro _ ⟨c, rfl⟩
  exact ⟨(0, -c), by change f 0 - g (-c) = g c; simp⟩

variable [CompleteSpace B] [CompleteSpace C] [CompleteSpace D] [NormOneClass D]
  [IsUltrametricDist D] [NormedAddCommGroup F] [IsUltrametricDist F] [NormedSpace K F]

/-- Characteristic p turns the projection error into an exact zero.
Only the support and weight conditions on individual monomials remain. -/
theorem tilted_not_surjective {p : ℕ} (hp : 0 < p) [CharP D p]
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ b, ‖f b‖ ≤ ‖b‖) (hg' : ∀ c, ‖g c‖ ≤ ‖c‖)
    (hfK : ∀ (a : K) (x : B), f (a • x) = a • f x)
    (hgK : ∀ (a : K) (x : C), g (a • x) = a • g x)
    {ι κ : Type*} {b : ι → B} {c : κ → C}
    (hB : GaussFamily K b) (hC : GaussFamily K c)
    (P : ℕ → D →+ F) (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hPK : ∀ n (a : K) x, P n (a • x) = a • P n x)
    (hdisc : ∀ n i, P n (f (b i)) = 0)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (lim : Tendsto r atTop (𝓝 0))
    (hann : ∀ n j, DegreeTest p (P n) (r n) (g (c j)))
    (test : ∀ n, ∃ x, ‖x‖ ≤ 1 ∧ ‖P n x‖ = 1) :
    ¬ Function.Surjective (boundary f g) := by
  let d : (B × C) →L[K] D :=
    { boundary f g with
      map_smul' := fun a x ↦ by
        change f (a • x.1) - g (a • x.2) = a • (f x.1 - g x.2)
        rw [hfK, hgK, smul_sub]
      cont := (hf.comp continuous_fst).sub (hg.comp continuous_snd) }
  intro hsurj
  obtain ⟨M, hM, hl⟩ := d.exists_preimage_norm_le hsurj
  obtain ⟨n, hn⟩ := ((lim.mul_const M).eventually
    (gt_mem_nhds (show (0 : ℝ) * M < 1 by simp))).exists
  obtain ⟨x, hx, hpx⟩ := test n
  obtain ⟨y, hy, hyn⟩ := hl x
  have hb : P n (f y.1) = 0 := by
    have H := hB.bound ((P n).comp f.toAddMonoidHom)
      (fun a v ↦ by change P n (f (a • v)) = a • P n (f v); rw [hfK, hPK])
      (fun v ↦ (hP n _).trans (hf' v)) (le_refl 0)
      (fun i ↦ norm_le_zero_iff.mpr (hdisc n i)) y.1
    rw [zero_mul] at H
    exact norm_le_zero_iff.mp H
  have hc : ‖P n (g y.2)‖ ≤ r n * ‖y.2‖ :=
    hC.bound ((P n).comp g.toAddMonoidHom)
      (fun a v ↦ by change P n (g (a • v)) = a • P n (g v); rw [hgK, hPK])
      (fun v ↦ (hP n _).trans (hg' v)) (hr n)
      (fun j ↦ (hann n j).bound hp (hP n) (by
        rw [CharP.cast_eq_zero, norm_zero]; exact hr n)) _
  change f y.1 - g y.2 = x at hy
  rw [← hy, map_sub, hb, zero_sub, norm_neg] at hpx
  rw [hpx] at hc
  exact (show r n * M < 1 from hn).not_ge (hc.trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans
      (hyn.trans (mul_le_of_le_one_right hM.le hx))) (hr n)))

end ScottishBook.Question02.Carry
end
