module

public import LocalPerfectoid.Questions.Q25.ArbitraryExtension

/-! # Integral traces of prescribed size over perfectoid fields

Interpolation at all conjugates yields an integral element whose trace
dominates any prescribed topologically nilpotent scalar. This gives a
bound independent of the degree, including for wild Galois extensions.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Scalar

open TauCeti TauCeti.Perfectoid TauCeti.Huber IsUltrametricDist

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [NormedAlgebra K L] [FiniteDimensional K L]

omit [CompleteSpace K] [IsUltrametricDist K] in
private theorem interpolate_trace [IsUltrametricDist L] (t : L)
    (h : ∀ s : Gal(L / K), s ≠ 1 → ∃ u c : L, ‖u‖ ≤ 1 ∧ ‖s u‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧
      c * (u - s u) = t) (s : Finset Gal(L / K)) (hs : 1 ∉ s) :
    ∃ F : Gal(L / K) → L, F 1 = t ^ s.card ∧ (∀ g ∈ s, F g = 0) ∧
      ∀ x : L, ‖x‖ ≤ 1 → ∃ y : L, ‖y‖ ≤ 1 ∧
      ‖∑ g : Gal(L / K), F g * (g x)‖ ≤ ‖∑ g : Gal(L / K), g y‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 1, by simp, by simp, fun x hx ↦ ⟨x, hx, by simp⟩⟩
  | @insert g s hg ih =>
    obtain ⟨F, hF, hz, hsum⟩ := ih (fun h ↦ hs (Finset.mem_insert_of_mem h))
    obtain ⟨u, c, hu, hgu, hc, he⟩ := h g (fun e ↦ hs (Finset.mem_insert.mpr (Or.inl e.symm)))
    refine ⟨fun a ↦ c * (F a * (a u) - g u * F a), ?_, ?_, ?_⟩
    · change c * (F 1 * u - g u * F 1) = _
      rw [hF, Finset.card_insert_of_notMem hg, pow_succ]
      calc
        _ = t ^ s.card * (c * (u - g u)) := by ring
        _ = _ := by rw [he]
    · intro a ha
      dsimp only
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [mul_comm (F a), sub_self, mul_zero]
      · rw [hz a ha, zero_mul, mul_zero, sub_self, mul_zero]
    · intro x hx
      have e : (∑ a : Gal(L / K), c * (F a * (a u) - g u * F a) * (a x)) =
          c * ((∑ a : Gal(L / K), F a * a (u * x)) - g u * (∑ a : Gal(L / K), F a * a x)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul]
        ring
      obtain ⟨y, hy, hy'⟩ := hsum (u * x)
        (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg x) hu).trans hx)
      obtain ⟨z, hz, hz'⟩ := hsum x hx
      have bd (a b : L) : ‖c * (a - g u * b)‖ ≤ max ‖a‖ ‖b‖ := by
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans
          ((show ‖a - g u * b‖ ≤ max ‖a‖ ‖g u * b‖ by
            rw [sub_eq_add_neg]; simpa only [norm_neg] using norm_add_le_max a (-(g u * b))).trans
              (max_le_max le_rfl ?_))
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hgu
      rw [e]
      rcases le_total ‖∑ g : Gal(L / K), g y‖ ‖∑ g : Gal(L / K), g z‖ with h | h
      · exact ⟨z, hz, (bd _ _).trans (max_le (hy'.trans h) hz')⟩
      · exact ⟨y, hy, (bd _ _).trans (max_le hy' (hz'.trans h))⟩

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] (L)
    [IsGalois K L]

include p in
/-- Every topologically nilpotent scalar is the trace of an integral
element. Neither the degree nor the ramification index enters the bound. -/
theorem integral_trace (v : K) (hv : ‖v‖ < 1) :
    ∃ y : L, ‖y‖ ≤ 1 ∧ Algebra.trace K L y = v := by
  classical
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  have := perfectoid_extension K L p
  let s : Finset Gal(L / K) := Finset.univ.erase 1
  obtain ⟨a, hpos, h1, hv'⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := L) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
    (show max ‖v‖ ‖(p : L)‖ < 1 from max_lt hv (IsPerfectoidField.norm_natCast_lt_one p L))
    (s.card + 1)
  have hle : max ‖v‖ ‖(p : L)‖ < ‖a‖ := hv'.trans_le
    (pow_le_of_le_one hpos.le h1.le (Nat.succ_ne_zero _))
  let t : powerBoundedSubring L := ⟨a, mem_powerBoundedSubring.mpr
    (isPowerBounded_iff_norm_le_one.mpr h1.le)⟩
  have ht : IsPseudoUniformizer (t : L) :=
    isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp hpos, h1⟩
  have hd : t ∣ (p : powerBoundedSubring L) :=
    powerBoundedSubring.dvd_iff_norm_le.mpr ((le_max_right _ _).trans hle.le)
  have hg (g : Gal(L / K)) (h : g ≠ 1) :
      ∃ u c : L, ‖u‖ ≤ 1 ∧ ‖g u‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ c * (u - g u) = a := by
    obtain ⟨u, w, c, he, hc⟩ := displacement p g.toRingEquiv
      g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
      g.symm.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
      (fun he ↦ h (AlgEquiv.ext he)) t ht hd
    have hu (x : powerBoundedSubring L) : ‖(x : L)‖ ≤ 1 :=
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.property)
    change g (u : L) = w at he
    exact ⟨u, c, hu u, by rw [he]; exact hu w, hu c, by rw [he]; exact congrArg Subtype.val hc⟩
  obtain ⟨F, hF, hz, hsum⟩ := interpolate_trace a hg s (Finset.notMem_erase _ _)
  obtain ⟨y, hy, he⟩ := hsum 1 (norm_one.le)
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun g h h' ↦ by
    rw [hz g (Finset.mem_erase.mpr ⟨h', h⟩), zero_mul]), map_one, mul_one,
    hF, norm_pow, ← trace_eq_sum_automorphisms, norm_algebraMap'] at he
  have htr : ‖v‖ < ‖Algebra.trace K L y‖ :=
    (le_max_left _ _).trans_lt (hv'.trans_le
      ((pow_le_pow_of_le_one hpos.le h1.le (Nat.le_succ _)).trans he))
  have h0 := norm_pos_iff.mp ((norm_nonneg v).trans_lt htr)
  refine ⟨(v / Algebra.trace K L y) • y, ?_, ?_⟩
  · rw [norm_smul, norm_div]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_lt_one (norm_pos_iff.mpr h0)).mpr htr).le).trans hy
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]

end ScottishTwentyFive.Eventual.Scalar
end
