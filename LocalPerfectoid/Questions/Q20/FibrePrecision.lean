module

public import LocalPerfectoid.Questions.Q20.WildCriterion

/-! # Changing the precision of the fixed-point test without inverting p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation

open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Kummer

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

/-- Approximation modulo a p-th power gives arbitrary precision after
passing to any characteristic-p quotient. -/
lemma precision_ideal (J : Ideal R) (hJ : (p : R) ∈ J) {u : R}
    (h : ∀ x : R, Good p (u ^ p) x) (n : ℕ) (hn : (u ^ p) ^ n ∈ J) (x : R) :
    ∃ y, x - y ^ p ∈ J := by
  let r := Ideal.Quotient.mk J
  have hd : ∀ a : R ⧸ J, ∃ b, (r u) ^ p ∣ a - b ^ p := by
    intro a
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, hb⟩ := h c
    exact ⟨r b, by simpa only [map_pow, map_sub] using map_dvd r hb⟩
  have hz : (p : R ⧸ J) = 0 := by
    rw [← map_natCast r]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hJ
  have h₁ : (r u ^ p) ^ n = 0 := by
    rw [← map_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  obtain ⟨y, hy⟩ := Split.change_precision (v := 0) (by rw [hz]) hd n (by rw [h₁]) (r x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨z, Ideal.Quotient.eq.mp (by rw [map_pow]; exact sub_eq_zero.mp (zero_dvd_iff.mp hy))⟩

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

local notation "S" => powerBoundedSubring A

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
lemma power_dvd (u w : S) (hu : IsPseudoUniformizer (u : A))
    (hw : IsPseudoUniformizer (w : A)) : ∃ n : ℕ, w ∣ u ^ n := by
  obtain ⟨v, hv⟩ := hw.isUnit.exists_right_inv
  have h := hu.isTopologicallyNilpotent.mul_const v
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
  change (u : A) ^ n = w.val * ((u : A) ^ n * v)
  rw [mul_left_comm, hv, mul_one]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem root_divisor (π : PseudoUniformizerRoots p A) (w : S) (hw : IsPseudoUniformizer (w : A)) :
    ∃ e : ℕ, π.rootPB e ∣ w := by
  obtain ⟨n, hn⟩ := power_dvd w (π.rootPB 0) hw
    (by rw [π.coe_rootPB]; exact π.isPseudoUniformizer_root_zero)
  refine ⟨n, ?_⟩
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero n hp.out.ne_zero)
    (show IsUnit (algebraMap (S) A (π.rootPB n)) by
      change IsUnit (π.rootPB n).val
      rw [π.coe_rootPB]
      exact (π.isPseudoUniformizer_root n).isUnit)).mp
  rw [π.rootPB_pow]
  exact hn.trans (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le)

end ScottishTwenty.Separation
end
