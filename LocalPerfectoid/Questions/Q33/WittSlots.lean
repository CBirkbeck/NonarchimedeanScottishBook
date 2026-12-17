module

public import LocalPerfectoid.Questions.Q33.WittWeight

/-!
# Distinct positions of the single-digit powers

The digits in positions `i+p*n` for `0 ≤ i < p` never overlap.
Consequently no carrying occurs in this part of a power expansion.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyThree.Witt
open WittVector Finset

variable (p : ℕ) [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  (x : S)

local notation "W" => WittVector p S

/-- One term of a Teichmüller expansion. -/
def atom (a : W) (i : ℕ) : W := teichmuller p (a.teichmullerCoeff i) * (p : W) ^ i

theorem atom_norm (a : W) (i : ℕ) : norm p x (atom p a i) = term p x a i := by
  rw [atom, shift, teich]
  rfl

/-- Terms with disjoint slots after taking `p`th powers of individual digits. -/
def slots (a : Fin p → W) (N : ℕ) : W :=
  ∑ i, (p : W) ^ i.val * ∑ n ≤ N, (atom p (a i) n) ^ p

private def index (w : Fin p × ℕ) := w.1.val + w.2 * p

private def decode (m : ℕ) : Fin p × ℕ := (⟨m % p, Nat.mod_lt _ hp.out.pos⟩, m / p)

private theorem recover (w : Fin p × ℕ) : decode p (index p w) = w := by
  ext <;> simp [decode, index, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.1.isLt,
    Nat.add_mul_div_right _ _ hp.out.pos, Nat.div_eq_of_lt w.1.isLt]

theorem slots_digit (a : Fin p → W) (N : ℕ) (i : Fin p) (n : ℕ) (hn : n ≤ N) :
    (slots p a N).teichmullerCoeff (i.val + n * p) =
      ((a i).teichmullerCoeff n) ^ p := by
  let b := fun m ↦ ((a (decode p m).1).teichmullerCoeff (decode p m).2) ^ p
  let s := (univ : Finset (Fin p)) ×ˢ Iic N
  have einj : Function.Injective (index p) := Function.LeftInverse.injective (recover p)
  have h : slots p a N =
      ∑ k ∈ s.image (index p), teichmuller p (b k) * (p : W) ^ k := by
    rw [sum_image einj.injOn, slots, sum_product]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    dsimp only [b]
    rw [recover, atom, mul_pow, ← map_pow, ← pow_mul]
    simp only [index, pow_add]
    ring
  rw [h, teichmullerCoeff_sum_teichmuller_mul_pow]
  have hmem : index p (i, n) ∈ s.image (index p) :=
    mem_image.mpr ⟨_, mem_product.mpr ⟨mem_univ i, mem_Iic.mpr hn⟩, rfl⟩
  change i.val + n * p ∈ s.image (index p) at hmem
  rw [ite_eq_left hmem]
  change ((a (decode p (index p (i, n))).1).teichmullerCoeff
    (decode p (index p (i, n))).2) ^ p = _
  rw [recover]

theorem slots_term (a : Fin p → W) (N : ℕ) (i : Fin p) (n : ℕ) (hn : n ≤ N) :
    term p x (slots p a N) (i.val + n * p) =
      Real.exp (-(i.val : ℝ)) * (term p x (a i) n) ^ p := by
  rw [term, slots_digit p a N i n hn, Weight.prime_pow, term, mul_pow,
    ← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_mul, neg_add, Real.exp_add,
    show -((n : ℝ) * p) = (p : ℝ) * -(n : ℝ) by ring]
  ring

end ScottishThirtyThree.Witt
end
