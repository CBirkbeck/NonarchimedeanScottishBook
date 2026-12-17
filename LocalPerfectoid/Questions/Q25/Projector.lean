module

public import LocalPerfectoid.Questions.Q25.Orbit

/-! # Interpolation for a moving Frobenius condition

Integral functions on a finite group obtained from its action cut out
the identity with one factor of a scalar lost at each other group element.
This controls the passage from invariants to the ambient integral ring.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function

variable {R : Type} [CommRing R]

section Group
variable (G : Type) [Group G] [Fintype G] [MulSemiringAction G R]
    (S : Subring R) (t : R) (hf : ∀ y, (∀ g : G, g • y = y) → y ∈ S)
    (hd : ∀ g : G, g ≠ 1 → ∃ u c : R, c ∈ S ∧ g • u ∈ S ∧ c * (u - g • u) = t)

include hf hd in
theorem separated_sum (s : Finset G) (hs : 1 ∉ s) :
    ∃ F : G → R, F 1 = t ^ s.card ∧ (∀ g ∈ s, F g = 0) ∧
      ∀ x : R, (∑ g : G, F g * (g • x)) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1, by simp, by simp, fun x ↦ hf _ ?_⟩
    intro s
    simp only [one_mul, Finset.smul_sum, smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft s) (fun g : G ↦ g • x)
  | @insert g s hg ih =>
    obtain ⟨F, hF, hz, hsum⟩ := ih (fun h ↦ hs (Finset.mem_insert_of_mem h))
    obtain ⟨u, c, hc, hu, he⟩ := hd g (fun h ↦ hs (Finset.mem_insert.mpr (Or.inl h.symm)))
    refine ⟨fun a ↦ c * (F a * (a • u) - (g • u) * F a), ?_, ?_, ?_⟩
    · dsimp only
      rw [one_smul, hF, Finset.card_insert_of_notMem hg, pow_succ]
      calc
        _ = t ^ s.card * (c * (u - g • u)) := by ring
        _ = _ := by rw [he]
    · intro a h
      dsimp only
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [mul_comm (F a), sub_self, mul_zero]
      · rw [hz a h, zero_mul, mul_zero, sub_self, mul_zero]
    · intro x
      have e : (∑ a : G, c * (F a * (a • u) - (g • u) * F a) * (a • x)) =
          c * ((∑ a : G, F a * (a • (u * x))) - (g • u) * (∑ a : G, F a * (a • x))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [smul_mul']
        ring
      rw [e]
      exact S.mul_mem hc (S.sub_mem (hsum _) (S.mul_mem hu (hsum _)))

include hf hd in
theorem interpolate (ht : t ∈ S) (x : R) : t ^ Fintype.card G * x ∈ S := by
  classical
  obtain ⟨F, hF, hz, hsum⟩ := separated_sum G S t hf hd (Finset.univ.erase 1)
    (Finset.notMem_erase _ _)
  have hx := hsum x
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun g hg h ↦ by
    rw [hz _ (Finset.mem_erase.mpr ⟨h, hg⟩), zero_mul]), hF, one_smul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hx
  have h := S.mul_mem ht hx
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fintype.card_pos (α := G))] at h
  exact h

end Group

variable (p : ℕ) [Fact p.Prime] (τ : R →+* R)

theorem approximation_subring (d : R) (hd : d ∣ (p : R)) (he : τ d = d) :
    ∃ S : Subring R, ∀ x, x ∈ S ↔ ∃ m : ℕ, ∃ y, d ∣ (τ ^ m) x - y ^ p := by
  let J := Ideal.span {d}
  have hpJ : (p : R) ∈ J := Ideal.mem_span_singleton.mpr hd
  let U (n : ℕ) := (Ideal.Quotient.powMk p hpJ).range.comap ((Ideal.Quotient.mk J).comp (τ ^ n))
  have hu (n : ℕ) (x : R) : x ∈ U n ↔ ∃ y, d ∣ (τ ^ n) x - y ^ p := by
    simp only [U, Subring.mem_comap, RingHom.mem_range, RingHom.comp_apply,
      Ideal.Quotient.powMk_apply]
    apply exists_congr
    intro y
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n x hx
    obtain ⟨y, hy⟩ := (hu n x).mp hx
    apply (hu _ _).mpr
    refine ⟨τ y, ?_⟩
    have h := map_dvd τ hy
    rw [he, map_sub, map_pow] at h
    rw [pow_succ']
    exact h
  refine ⟨⨆ n, U n, fun x ↦ ?_⟩
  rw [Subring.mem_iSup_of_directed hm.directed_le]
  exact exists_congr fun n ↦ hu n x

variable (G : Type) [Group G] [Fintype G] [MulSemiringAction G R]

local notation "d" => Fintype.card G

/-- Invariant elements and scalars are enough to test eventual
Frobenius surjectivity, at the cost of a smaller modulus. -/
theorem orbit_ascent (w : R) (hw : τ w = w)
    (hd : (w ^ p) ^ (d + 1) ∣ (p : R)) (hr : IsLeftRegular ((w ^ p) ^ d))
    (hc : ∀ z : R, (w ^ d) ^ p ∣ z ^ p → w ^ d ∣ z)
    (hs : ∀ g : G, g ≠ 1 → ∃ u c : R, (∃ a, (p : R) ∣ c - a ^ p) ∧ (∃ b, (p : R) ∣ g • u - b ^ p) ∧
      c * (u - g • u) = w ^ p)
    (H : ∀ x : R, (∀ g : G, g • x = x) → ∃ m : ℕ, ∃ y, (w ^ p) ^ (d + 1) ∣ (τ ^ m) x - y ^ p) :
    ∀ x : R, ∃ m : ℕ, ∃ y, w ^ p ∣ (τ ^ m) x - y ^ p := by
  obtain ⟨S, hS⟩ := approximation_subring p τ _ hd (by rw [map_pow, map_pow, hw])
  have hf : ∀ y, (∀ g : G, g • y = y) → y ∈ S := fun y hy ↦ (hS _).mpr (H y hy)
  have hmem (x : R) (h : ∃ y, (p : R) ∣ x - y ^ p) : x ∈ S := by
    obtain ⟨y, hy⟩ := h
    exact (hS x).mpr ⟨0, y, hd.trans hy⟩
  have hl : ∀ g : G, g ≠ 1 → ∃ u c : R, c ∈ S ∧ g • u ∈ S ∧
      c * (u - g • u) = w ^ p := by
    intro g hg
    obtain ⟨u, c, ha, hb, he⟩ := hs g hg
    exact ⟨u, c, hmem _ ha, hmem _ hb, he⟩
  have ht : w ^ p ∈ S := hmem _ ⟨w, by simp⟩
  intro x
  obtain ⟨m, y, hy⟩ := (hS _).mp (interpolate G S _ hf hl ht x)
  rw [map_mul, map_pow, map_pow, show (τ ^ m) w = w by
    rw [RingHom.coe_pow, iterate_fixed hw], pow_succ] at hy
  have hz : (w ^ p) ^ d ∣ y ^ p := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_right ((w ^ p) ^ d) ((τ ^ m) x))
      ((dvd_mul_right _ _).trans hy)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hz
  obtain ⟨z, rfl⟩ := hc y hz
  obtain ⟨a, ha⟩ := hy
  refine ⟨m, z, a, hr ?_⟩
  rw [mul_pow, ← pow_mul w d, Nat.mul_comm, pow_mul, mul_assoc] at ha
  simpa only [mul_sub] using ha

end ScottishTwentyFive.Eventual
end
