module
public import LocalPerfectoid.Questions.Q30.AmbientBound

/-! # Principal quotients near the outer irrational radius -/
@[expose] public section
noncomputable section
namespace ScottishThirty.AmbientBound
open Annulus Radii Patching Restricted

variable {k : Type} [Field k] {l t r : ℝ}

theorem cut (hl : l ≤ t) (hr : t ≤ r) :
    Cut (Annulus.res (k := k) le_rfl hl hr) (Annulus.res hl hr le_rfl)
      (ev hl le_rfl) (ev le_rfl hr) where
  comm := cut_comm hl hr
  sep _ _ h _ := res_inj le_rfl hl hr h
  glue := Annulus.glue hl hr
  diff d := by
    obtain ⟨L, U, _, _, he⟩ := split_difference (k := k) hl hr
    exact ⟨_, _, he d⟩

theorem near (h : l < b) {d e : ℝ} (hs : b ∈ Set.Ioo d e) :
    ∃ q : ℚ, l < q ∧ (q : ℝ) < b ∧ Set.Icc (q : ℝ) b ⊆ Set.Ioo d e := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (max_lt h hs.1)
  exact ⟨q, (max_lt_iff.mp hq).1, hq', fun _ ht ↦
    ⟨(max_lt_iff.mp hq).2.trans_le ht.1, ht.2.trans_lt hs.2⟩⟩

theorem outer_artinian (q : ℚ) (h : (q : ℝ) < b) (g : R k q b) (hg : g ≠ 0) :
    IsArtinianRing (R k q b ⧸ Ideal.span {g}) := by
  obtain ⟨d, e, hs, hu⟩ := unit_near_irrational h.le le_rfl irrational_b hg
  obtain ⟨t, hl, hr, ht⟩ := near h hs
  have hu' := hu hl.le hr.le le_rfl ht
  have he : IsUnit (ev hl.le le_rfl (Annulus.res le_rfl hl.le hr.le g)) := by
    rw [cut_comm]
    exact hu'.map _
  have ha : IsArtinianRing (R k q t ⧸ Ideal.span {Annulus.res le_rfl hl.le hr.le g}) := by
    have := ordinary_domain k hl.le
    have := ordinary_dimension k q t (Rat.cast_le.mp hl.le)
    have := noetherian_ordinary k q t (Rat.cast_le.mp hl.le)
    rw [artinian_mod_iff]
    intro P hp H
    exact hp.isMaximal_of_ne_bot (fun e ↦ hg ((map_eq_zero_iff _
      (res_inj le_rfl hl.le hr.le)).mp (Ideal.mem_bot.mp (e ▸ H))))
  have : Subsingleton (R k t b ⧸ Ideal.span {Annulus.res hl.le hr.le le_rfl g}) := by
    rw [Ideal.span_singleton_eq_top.mpr hu']
    infer_instance
  exact @RingEquiv.isArtinianRing _ _ _ _ ((cut hl.le hr.le).separate g he).symm inferInstance

theorem outer_dim (k : Type) [Field k] (q : ℚ) (h : (q : ℝ) < b) :
    IsNoetherianRing (R k q b) ∧ ringKrullDim (R k q b) ≤ 1 := by
  have hn : IsNoetherianRing (R k q b) := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hi : I = ⊥
    · rw [hi]; exact Submodule.fg_bot
    obtain ⟨g, hg, hg'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    have := outer_artinian q h g hg'
    exact (noetherian_quotient_iff g).mp inferInstance I hg
  refine ⟨hn, ?_⟩
  have := ordinary_domain k h.le
  rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
  apply Ring.KrullDimLE.mk₁'
  intro I hi hp
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact (artinian_mod_iff g).mp (outer_artinian q h g hg') I hp hg

theorem finite_dim {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A]
    (h : ringKrullDim A ≤ 1) (f : A →+* B) (hf : f.Finite) :
    IsNoetherianRing B ∧ ringKrullDim B ≤ 1 := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hh : StrictMono (PrimeSpectrum.comap (algebraMap A B)) := fun P Q h ↦ by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal, PrimeSpectrum.comap_asIdeal,
      PrimeSpectrum.comap_asIdeal]
    exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).2 h)
  exact ⟨IsNoetherianRing.of_finite A B, (Order.krullDim_le_of_strictMono _ hh).trans h⟩

theorem zero_dim {A : Type} [NormedCommRing A] [IsUltrametricDist A] :
    ringKrullDim (Series 0 A) ≤ ringKrullDim A := by
  apply ringKrullDim_le_of_surjective (algebraMap A (Series 0 A))
  intro x
  refine ⟨entry x 0, Patching.Restricted.ext fun i ↦ ?_⟩
  have hi : i = 0 := by ext j; exact Fin.elim0 j
  subst i
  unfold entry
  rw [TauCeti.Huber.coe_algebraMap_restrictedMvPowerSeriesSubring,
    ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C]
  simp

abbrev outerMap (h : l ≤ t) (h' : t ≤ b) :=
  Patching.Restricted.map 1 (Annulus.res (k := k) h h' le_rfl) (res_cont _ _ _)

theorem outer_quotient (g : Series 1 (R k a b)) (hg : g ≠ 0) :
    ∃ (q : ℚ) (hl : a < q) (hr : (q : ℝ) < b),
      IsNoetherianRing (Series 1 (R k q b) ⧸ Ideal.span {outerMap hl.le hr.le g}) ∧
      ringKrullDim (Series 1 (R k q b) ⧸ Ideal.span {outerMap hl.le hr.le g}) ≤ 1 := by
  have hn : ∃ i, entry g i ≠ 0 := by
    by_contra! H
    exact hg (Patching.Restricted.ext fun i ↦ (H i).trans (map_zero (MvPowerSeries.coeff i)).symm)
  obtain ⟨m, u, d, e, hs, ⟨i, hi⟩, hv⟩ := normalize_family a_le_b le_rfl irrational_b
    (entry g) (Patching.Restricted.null g) hn
  obtain ⟨q, hl, hr, ht⟩ := near ((a_lt_s 0).trans (s_lt_b 0)) hs
  refine ⟨q, hl, hr, ?_⟩
  let B := R k q b
  let G := outerMap hl.le hr.le g
  let f := algebraMap B (Series 1 B) (term m 1) * G
  have hsmall (j : Fin 1 →₀ ℕ) : ‖MvPowerSeries.coeff j f.val - c q b (u j)‖ < 1 := by
    unfold f
    rw [Subring.coe_mul, TauCeti.Huber.coe_algebraMap_restrictedMvPowerSeriesSubring,
      ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C_mul]
    exact hv hl.le hr.le le_rfl ht j
  have hone : ‖MvPowerSeries.coeff i f.val‖ = 1 := by
    have h' := hsmall i
    rw [sub_eq_add_neg] at h'
    have he : ‖ - c q b (u i)‖ = 1 := (norm_neg _).trans (const_norm hi)
    exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max
      ((h'.trans_eq he.symm).trans_le (le_max_right _ _))).trans he
  obtain ⟨f', hf⟩ := Weierstrass.finite (n := 0) (φ := c (k := k) q b)
    (fun _ ha ↦ const_norm ha) f (fun j ↦ ⟨u j, hsmall j⟩) ⟨i, hone⟩ (Ideal.span {G})
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨hN, hd⟩ := outer_dim k q hr
  have : IsNoetherianRing (Series 0 B) := noetherian_zero
  exact finite_dim (zero_dim.trans hd) f' hf

end ScottishThirty.AmbientBound
end
