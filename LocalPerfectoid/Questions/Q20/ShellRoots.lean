module
public import LocalPerfectoid.Questions.Q20.ShellPow

/-! # Gluing approximate Frobenius roots while fixing a boundary value -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology

variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, NormedCommRing (F i)] [∀ i, IsUltrametricDist (F i)]
  (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)

/-- Given local Frobenius surjectivity and prescribed approximate
roots near the boundary, lift to compatible roots on all annuli.
The output agrees with the prescription modulo a null family.
The accuracy changes from s^p to r^p, where r ≥ MKs. -/
theorem roots {p : ℕ} (hp : p.Prime)
    (hne : ∀ i, ‖(1 : E i)‖ ≤ 1) (hnf : ∀ i, ‖(1 : F i)‖ ≤ 1)
    (hpe : ∀ i (x : E i), ‖x ^ p‖ = ‖x‖ ^ p) (hpf : ∀ i (x : F i), ‖x ^ p‖ = ‖x‖ ^ p)
    (hL : ∀ i, Continuous (L i)) (hR : ∀ i, Continuous (R i))
    (hL' : ∀ i z, ‖L i z‖ ≤ ‖z‖) (hR' : ∀ i z, ‖R i z‖ ≤ ‖z‖)
    {M K θ : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K) (ht : 0 ≤ θ) (hq : θ * (M * K) < 1)
    (split : ∀ (i : ℕ) (w : F i), ∃ x : ∀ j, E j, (∀ j, ‖x j‖ ≤ M * ‖w‖) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → adj L R x j = 0) ∧ adj L R x i = w)
    (weight : ∀ i, ∃ (a : ∀ j, E j) (b : F i),
      (∀ j, ‖a j‖ ≤ 1) ∧ (∀ j, j ≤ i → L j (a j) = R j (a (j + 1))) ∧
      L i (a i) * b = 1 ∧ ‖b‖ ≤ K ∧ ‖L (i + 1) (a (i + 1))‖ ≤ θ)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) (hscale : M * K * s ≤ r)
    (hp' : ∀ i, ‖(p : E i)‖ ≤ s ^ p)
    (frob : ∀ i (x : E i), ‖x‖ ≤ 1 → ∃ y : E i, ‖y ^ p - x‖ ≤ s ^ p)
    (x : ∀ j, E j) (hx : ∀ i, ‖x i‖ ≤ 1) (he : ∀ i, L i (x i) = R i (x (i + 1)))
    (y : ∀ j, E j) (hy : ∀ᶠ i in atTop, ‖(y i) ^ p - x i‖ ≤ s ^ p)
    (hz : Tendsto (fun i ↦ ‖adj L R y i‖) atTop (𝓝 0)) :
    ∃ z : ∀ j, E j, (∀ i, L i (z i) = R i (z (i + 1))) ∧
      (∀ i, ‖z i‖ ≤ 1 ∧ ‖(z i) ^ p - x i‖ ≤ r ^ p) ∧
      Tendsto (fun i ↦ ‖y i - z i‖) atTop (𝓝 0) := by
  classical
  choose v hv using fun i ↦ frob i _ (hx i)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  let w (i : ℕ) := if N ≤ i then y i else v i
  have hw (i) : ‖(w i) ^ p - x i‖ ≤ s ^ p := by
    unfold w
    split
    · exact hN _ ‹_›
    · exact hv i
  have hw' (i) : ‖w i‖ ≤ 1 :=
    approx_integral hp (hpe i) (hx i) ((hw i).trans (pow_le_one₀ hs (hsr.trans hr)))
  have hwz : Tendsto (fun i ↦ ‖adj L R w i‖) atTop (𝓝 0) := by
    refine hz.congr' (eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩)
    change ‖L i (y i) - R i (y (i + 1))‖ = ‖L i (w i) - R i (w (i + 1))‖
    rw [show w i = y i from ite_eq_left hi, show w (i + 1) = y (i + 1) from ite_eq_left (by omega)]
  have hb (i) : ‖adj L R w i‖ ≤ s := by
    have hf : ‖(p : F i)‖ ≤ s ^ p := by
      rw [← map_natCast (L i)]
      exact (hL' _ _).trans (hp' _)
    refine close_roots hp (hnf i) (hpf i) hs hf (L i (w i)) (R i (w (i + 1)))
      ((hL' _ _).trans (hw' i)) ((hR' _ _).trans (hw' _)) ?_
    have hl := (hL' i _).trans (hw i)
    have hr' := (hR' i _).trans (hw (i + 1))
    rw [map_sub, map_pow, he] at hl
    rw [map_sub, map_pow] at hr'
    simpa only [sub_sub_sub_cancel_right] using
      (ultrametric_sub _ _).trans (max_le hl hr')
  obtain ⟨u, hu, hu', hu''⟩ := weighted L R hL hR hL' hm hk ht hq split weight _ hwz hb
  refine ⟨fun i ↦ w i - u i, ?_, ?_, ?_⟩
  · intro i
    have hd := congrFun hu i
    change L i (u i) - R i (u (i + 1)) = L i (w i) - R i (w (i + 1)) at hd
    rw [map_sub, map_sub]
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm, ← hd, sub_self]
  · intro i
    have hpow := pow_le_pow_left₀ hs hsr p
    exact correct_root hp (hne i) (hpe i) hr ((hp' i).trans hpow)
      _ _ _ (hw' i) ((hu' i).trans hscale) ((hw i).trans hpow)
  · refine hu''.congr' (eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩)
    change ‖u i‖ = ‖y i - (w i - u i)‖
    rw [show w i = y i from ite_eq_left hi, sub_sub_cancel]

end ScottishTwenty.Shell
end
