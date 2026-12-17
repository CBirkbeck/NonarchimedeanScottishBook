module

public import LocalPerfectoid.Questions.Q25.Precision

/-! # Finite recursive Frobenius tests on an integral ring

The zeroth test is vacuous. At each subsequent level both the proposed
root and the normalized error must pass the previous test.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function

variable {S R : Type} [CommRing S] [CommRing R] (p : ℕ) (u : R)

/-- The integral Frobenius test of depth n at precision u. -/
def Digits : ℕ → R → Prop
  | 0, _ => True
  | n + 1, x => ∃ a b, Digits n a ∧ Digits n b ∧ x = a ^ p + u * b

namespace Digits

theorem one (x : R) : Digits p u 1 x ↔ ∃ a, u ∣ x - a ^ p := by
  constructor
  · rintro ⟨a, b, _, _, h⟩
    exact ⟨a, b, by rw [h, add_sub_cancel_left]⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, trivial, trivial, by rw [← h, add_sub_cancel]⟩

variable (σ : R →+* R) (hu : σ u = u)

include hu in
theorem iterate (m n : ℕ) (x : R) (hx : Digits p u n x) :
    Digits p u n ((σ ^ m) x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    exact ⟨_, _, ih a ha, ih b hb, by
      rw [map_add, map_pow, map_mul, show (σ ^ m) u = u by rw [RingHom.coe_pow, iterate_fixed hu]]⟩

include hu in
theorem later (n : ℕ) {m l : ℕ} (hl : m ≤ l) (x : R)
    (h : Digits p u n ((σ ^ m) x)) : Digits p u n ((σ ^ l) x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm, pow_add]
  exact iterate p u σ hu k n _ h

include hu in
theorem eventually (H : ∀ x, ∃ m : ℕ, ∃ a, u ∣ (σ ^ m) x - a ^ p)
    (n : ℕ) (x : R) : ∃ m : ℕ, Digits p u n ((σ ^ m) x) := by
  induction n generalizing x with
  | zero => exact ⟨0, trivial⟩
  | succ n ih =>
    obtain ⟨m, a, b, h⟩ := H x
    obtain ⟨i, hi⟩ := ih a
    obtain ⟨j, hj⟩ := ih b
    let k := max i j
    refine ⟨k + m, _, _, later p u σ hu n (le_max_left i j) a hi,
      later p u σ hu n (le_max_right i j) b hj, ?_⟩
    rw [pow_add]
    change (σ ^ k) ((σ ^ m) x) = ((σ ^ k) a) ^ p + u * (σ ^ k) b
    rw [show (σ ^ m) x = a ^ p + u * b by rw [← h, add_sub_cancel],
      map_add, map_pow, map_mul, show (σ ^ k) u = u by rw [RingHom.coe_pow, iterate_fixed hu]]

include hu in
theorem simultaneous {I : Type} [Fintype I] (t : I → R)
    (H : ∀ x, ∃ m : ℕ, ∃ a, u ∣ (σ ^ m) x - a ^ p) (n : ℕ) :
    ∃ m : ℕ, ∀ i, Digits p u n ((σ ^ m) (t i)) := by
  choose m hm using fun i ↦ eventually p u σ hu H n (t i)
  exact ⟨Finset.univ.sup m, fun i ↦ later p u σ hu n (Finset.le_sup (f := m)
    (Finset.mem_univ i)) _ (hm i)⟩

variable (j : S →+* R) (d : S) (hF : ∀ s : S, ∃ a, d ∣ s - a ^ p)

include hF in
theorem constant (n : ℕ) (s : S) : Digits p (j d) n (j s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a, b, h⟩ := hF s
    exact ⟨_, _, ih a, ih b, by rw [← map_pow, ← map_mul, ← map_add, ← h, add_sub_cancel]⟩

variable [hp : Fact p.Prime] (hd : d ∣ (p : S))

include hd hF in
/-- No flatness or reducedness is needed to obtain the subring. -/
theorem ring (n : ℕ) : ∃ T : Subring R, ∀ x, x ∈ T ↔ Digits p (j d) n x := by
  induction n with
  | zero => exact ⟨⊤, fun x ↦ iff_of_true (Subring.mem_top x) trivial⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    let u : T := ⟨j d, (hT _).mpr (constant p j d hF n d)⟩
    let J := Ideal.span {u}
    have hJ : (p : T) ∈ J := by
      obtain ⟨e, he⟩ := hd
      apply Ideal.mem_span_singleton.mpr
      refine ⟨⟨j e, (hT _).mpr (constant p j d hF n e)⟩, Subtype.ext ?_⟩
      change ((p : T) : R) = j d * j e
      rw [Subring.coe_natCast, ← map_mul, ← he, map_natCast]
    let V := (Ideal.Quotient.powMk p hJ).range.comap (Ideal.Quotient.mk J)
    have hV (x : T) : x ∈ V ↔ ∃ y : T, u ∣ x - y ^ p := by
      simp only [V, Subring.mem_comap, RingHom.mem_range, Ideal.Quotient.powMk_apply]
      apply exists_congr
      intro y
      rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨V.map T.subtype, fun x ↦ ?_⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, b, hb⟩ := (hV y).mp hy
      refine ⟨a, b, (hT _).mp a.property, (hT _).mp b.property, ?_⟩
      have he : y = a ^ p + u * b := by rw [← hb, add_sub_cancel]
      rw [he, map_add, map_pow, map_mul]
      rfl
    · rintro ⟨a, b, ha, hb, rfl⟩
      let A : T := ⟨a, (hT _).mpr ha⟩
      let B : T := ⟨b, (hT _).mpr hb⟩
      refine ⟨A ^ p + u * B, (hV _).mpr ⟨A, B, by rw [add_sub_cancel_left]⟩, ?_⟩
      rw [map_add, map_pow, map_mul]
      rfl

theorem multiple (n : ℕ) (x : R) (hx : u ^ n ∣ x) : Digits p u n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨0, u ^ n * b, ih 0 (dvd_zero _), ih _ (dvd_mul_right _ _), by
      rw [zero_pow hp.out.ne_zero, zero_add, pow_succ', mul_assoc]⟩

end Digits
end ScottishTwentyFive.Eventual
end
