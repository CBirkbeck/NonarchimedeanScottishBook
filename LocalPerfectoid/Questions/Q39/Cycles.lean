module

public import LocalPerfectoid.Questions.Q39.Alternation

/-! # Cycles and boundaries in the augmented alternating Čech complex -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

theorem raise_add (a b : ℕ) (x : Cochains R α k) :
    raiseBy f b _ (raiseBy f a _ x) = raiseBy f (a + b) _ x := by
  funext t
  rw [raise_apply, raise_apply, raise_apply, add_comm, pow_add, mul_assoc]

theorem fraction_smul (m : ℕ) (w : R) (x : Cochains R α k) :
    fraction f m (w • x) = w • fraction f m x := by
  funext t
  simp only [fraction, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
  rw [mul_left_comm]

theorem cocycle_iff [Finite α] (z : Sections f k) :
    Regular f z ∧ Alternating f z ∧ delta f z = 0 ↔
      ∃ m, ∃ x ∈ cycles f m k, fraction f m x = z := by
  constructor
  · rintro ⟨hz, ha, hd⟩
    obtain ⟨m, x, hx, rfl⟩ := (alternating_iff f z).mp ⟨hz, ha⟩
    rw [delta_fraction] at hd
    obtain ⟨n, hn⟩ := (equal_iff f m _ (0 : Cochains R α (k + 1))).mp
      (hd.trans (fraction_zero f m).symm)
    refine ⟨m + n, _, ⟨raise_terms f hx n, ?_⟩, raise_fraction f m n x⟩
    apply LinearMap.mem_ker.mpr
    rw [raise_diff, hn, map_zero]
  rintro ⟨m, x, hx, rfl⟩
  refine ⟨regular_fraction f hx.1.2, alternating_fraction f m hx.1.1, ?_⟩
  rw [delta_fraction, LinearMap.mem_ker.mp hx.2, fraction_zero]

/-- The primitive lies on the same charts. It may require an arbitrarily
large exponent compared with the given numerator. -/
def IsBoundary (z : Sections f (k + 1)) :=
  ∃ y : Sections f k, Regular f y ∧ Alternating f y ∧ delta f y = z

theorem boundary_iff [Finite α] (m : ℕ) (x : Cochains R α (k + 1)) :
    IsBoundary f (fraction f m x) ↔ ∃ n, ∃ y ∈ terms f (m + n) k,
      differential (fun i ↦ f i ^ (m + n)) k y = raiseBy f n _ x := by
  constructor
  · rintro ⟨z, hz, ha, hd⟩
    obtain ⟨l, y, hy, rfl⟩ := (alternating_iff f z).mp ⟨hz, ha⟩
    let y' := raiseBy f m k y
    have hy' : y' ∈ terms f (m + l) k := by rw [add_comm]; exact raise_terms f hy m
    have h' : fraction f (m + l) y' = fraction f l y := by
      rw [add_comm]; exact raise_fraction f l m y
    rw [← h', delta_fraction, ← raise_fraction f m l x] at hd
    obtain ⟨n, hn⟩ := (equal_iff ..).mp hd
    refine ⟨l + n, raiseBy f n _ y', ?_, ?_⟩
    · rw [← add_assoc]; exact raise_terms f hy' n
    · rw [← add_assoc, raise_diff, hn, raise_add]
  rintro ⟨n, y, hy, he⟩
  refine ⟨fraction f (m + n) y, regular_fraction f hy.2, alternating_fraction f _ hy.1, ?_⟩
  rw [delta_fraction, he, raise_fraction]

end ScottishThirtyNine.Charts
end
