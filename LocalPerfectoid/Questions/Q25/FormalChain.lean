module

public import LocalPerfectoid.Questions.Q25.Eventual

/-! # A stopping rule for the nilradical test on an invariant presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

variable {P : Type} [CommRing P] (u : P →+* P) (J : Ideal P)

/-- The set of elements sent into J by the n-th iterate. -/
def pull (n : ℕ) : Ideal P := J.comap (u ^ n)

theorem pull_succ (n : ℕ) : pull u J (n + 1) = (pull u J n).comap u := by
  ext a
  unfold pull
  rw [pow_succ]
  rfl

theorem pull_const {n : ℕ} (h : pull u J n = pull u J (n + 1)) (m : ℕ) :
    pull u J n = pull u J (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, pull_succ, ← ih, ← pull_succ]
    exact h

variable (hu : ∀ x ∈ J, u x ∈ J)

include hu in
theorem pull_mono : Monotone (pull u J) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change (u ^ (n + 1)) x ∈ J
  rw [pow_succ']
  exact hu _ hx

include hu in
theorem pull_stops [IsNoetherianRing P] : ∃ n : ℕ, pull u J n = pull u J (n + 1) := by
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian P P) ⟨pull u J, pull_mono u J hu⟩
  exact ⟨m, hm _ (Nat.le_succ _)⟩

include hu in
/-- One equality of successive inverse images suffices to decide whether
any positive iterate sends the radical to J. -/
theorem pull_iff (n : ℕ) (hn : pull u J n = pull u J (n + 1)) :
    J.radical ≤ pull u J n ↔ ∃ k : ℕ, 0 < k ∧ J.radical ≤ pull u J k := by
  constructor
  · exact fun h ↦ ⟨n + 1, Nat.succ_pos _, h.trans hn.le⟩
  · rintro ⟨k, _, hk⟩
    rw [pull_const u J hn k]
    exact hk.trans (pull_mono u J hu (Nat.le_add_left _ _))

end ScottishTwentyFive.Eventual.Formal
end
