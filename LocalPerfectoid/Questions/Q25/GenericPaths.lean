module

public import LocalPerfectoid.Questions.Q25.IntegralAscent
public import LocalPerfectoid.Questions.Q25.Degree

/-! # From eventual roots along generic paths to a common iterate -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open Function Generic TauCeti

variable {D : Type} [CommRing D] [Ring.IsNagata D] (p : ℕ) [hp : Fact p.Prime]
    (σ : D →+* D)

local notation "P" => minimalPrimes D

local instance prime (i : P) : i.val.IsPrime := i.property.1.1

omit [Ring.IsNagata D] in
private theorem path_map (v : ℕ → P)
    (hv : ∀ n, (v (n + 1)).val.comap σ = (v n).val) (m k : ℕ) :
    ∃ f : L (v m) →+* L (v (m + k)), ∀ a : D,
      f (algebraMap D (L (v m)) a) = algebraMap D (L (v (m + k))) ((σ ^ k) a) := by
  apply lift_factor
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ← Nat.add_assoc]
    exact ih.trans (congrArg (Ideal.comap (σ ^ k)) (hv (m + k)).symm)

omit hp [Ring.IsNagata D] in
private theorem path_later (v : ℕ → P)
    (hv : ∀ n, (v (n + 1)).val.comap σ = (v n).val)
    {a : D} {n m : ℕ} (hn : ∃ y : L (v n), algebraMap D (L (v n)) ((σ ^ n) a) = y ^ p)
    (hle : n ≤ m) :
    ∃ y : L (v m), algebraMap D (L (v m)) ((σ ^ m) a) = y ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨f, hf⟩ := path_map σ v hv n k
  obtain ⟨y, hy⟩ := hn
  refine ⟨f y, ?_⟩
  rw [← map_pow, ← hy, hf, show σ ^ (n + k) = (σ ^ k) * (σ ^ n) by rw [add_comm, pow_add]]
  rfl

/-- Each initial component has a compatible path and every element acquires
a generic p-th root somewhere along it. The time can depend on both. -/
theorem eventual_generic [Nontrivial D] [IsReduced D] [CharP D p]
    (H : ∀ q : P, ∃ v : ℕ → P, v 0 = q ∧
      (∀ n, (v (n + 1)).val.comap σ = (v n).val) ∧
      ∀ a : D, ∃ n : ℕ, ∃ y : L (v n), algebraMap D (L (v n)) ((σ ^ n) a) = y ^ p) :
    Surjective (fun x : Tower σ ↦ x ^ p) := by
  classical
  let : Finite P := (minimalPrimes.finite_of_isNoetherianRing D).to_subtype
  choose v h0 hv he using H
  have surj (m : ℕ) : Surjective (fun q ↦ v q m) := by
    apply Finite.injective_iff_surjective.mp
    intro q r e
    induction m with
    | zero => exact (h0 q).symm.trans (e.trans (h0 r))
    | succ m ih =>
      apply ih
      apply Subtype.ext
      exact (hv q m).symm.trans ((congrArg (fun t : P ↦ t.val.comap σ) e).trans (hv r m))
  have combine (a : D) (d : ℕ)
      (h : ∀ q : P, ∃ n : ℕ, ∃ y : L (v q n),
        algebraMap D (L (v q n)) ((σ ^ n) a) = y ^ d) :
      ∃ n : ℕ, ∀ m ≥ n, ∀ i : P, ∃ y : L i,
        algebraMap D (L i) ((σ ^ m) a) = y ^ d := by
    choose n hn using h
    obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
    refine ⟨N, fun m hm i ↦ ?_⟩
    obtain ⟨q, rfl⟩ := surj m i
    exact path_later d σ (v q) (hv q) (hn q) ((hN (Set.mem_range_self q)).trans hm)
  have one (a : D) := combine a p (fun q ↦ he q a)
  have deep (q : P) (a : D) (e : ℕ) :
      ∃ n : ℕ, ∃ y : L (v q n), algebraMap D (L (v q n)) ((σ ^ n) a) = y ^ (p ^ e) := by
    induction e with
    | zero => exact ⟨0, algebraMap D (L (v q 0)) a, by simp⟩
    | succ e ih =>
      obtain ⟨n, y, hy⟩ := ih
      obtain ⟨u, w, hw⟩ := fractions (v q n) y
      obtain ⟨r, hr⟩ := one u
      obtain ⟨s, hs⟩ := one w
      let k := max r s
      obtain ⟨b, hb⟩ := hr k (le_max_left _ _) (v q (n + k))
      obtain ⟨c, hc⟩ := hs k (le_max_right _ _) (v q (n + k))
      obtain ⟨f, hf⟩ := path_map σ (v q) (hv q) n k
      have hfy : f y = (b / c) ^ p := by
        change algebraMap D (L (v q n)) u / algebraMap D (L (v q n)) w = y at hw
        rw [← hw, map_div₀, hf, hf, hb, hc, div_pow]
      refine ⟨n + k, b / c, ?_⟩
      rw [show σ ^ (n + k) = (σ ^ k) * (σ ^ n) by rw [add_comm, pow_add]]
      exact (hf ((σ ^ n) a)).symm.trans (by rw [hy, map_pow, hfy, ← pow_mul, pow_succ'])
  have : Nontrivial (Total D) := (faithful (D := D)).nontrivial
  have : CharP (Total D) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (algebraMap D (Total D)), CharP.cast_eq_zero D p, map_zero])
  have := finite_normalization (D := D)
  obtain ⟨e, h⟩ := Components.uniform_height (D := D) (S := Total D) p
  rw [surjective_power_iff]
  intro a
  obtain ⟨n, hn⟩ := combine a (p ^ (e + 1)) (fun q ↦ deep q a (e + 1))
  choose y hy using hn n le_rfl
  have hy' : algebraMap D (Total D) ((σ ^ n) a) = y ^ (p ^ (e + 1)) := funext hy
  obtain ⟨b, hb⟩ := h y (e + 1) ⟨_, hy'⟩
  refine ⟨n, b, faithful ?_⟩
  rw [hy', map_pow, hb, ← pow_mul, pow_succ]

end ScottishTwentyFive.Eventual.Local
end
