module

public import Std

/-!
# The sparse exponent monoid in characteristic p

The monomials in the positive-characteristic construction have two exponent
triples, one for each of the pairs (P,X) and (Q,Y). Both use the same
Z-degree. This file proves the obstruction at degree 1/p and the availability
of arbitrarily large shifts of either sign at every positive p-power degree.

All rational inequalities are exact. No primality assumption is needed here.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

/-- Membership in ℤ[1/p] within the rationals. -/
def InGrid (p : Nat) (x : Rat) : Prop :=
  ∃ (k : Nat) (a : Int), x * (↑(p ^ k : Nat) : Rat) = ↑a

/-- The nonnegative part of the exponent group. -/
def Degree (p : Nat) (d : Rat) : Prop :=
  ∃ k n : Nat, d * (↑(p ^ k : Nat) : Rat) = ↑n

/-- Sizes of the sparse generators. -/
def size (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 100 * p ^ (k + 1) * size p k

/-- Change sign at each successive index. -/
def orient (k : Nat) (x : Rat) : Rat :=
  if k % 2 = 0 then x else -x

/-- Membership of (m,i,d), the exponents of P^m X^i Z^d, in the
additive monoid of the construction. -/
inductive Mem (p : Nat) : Rat → Rat → Rat → Prop
  | cone {m i : Rat} : InGrid p m → InGrid p i → -m ≤ i → i ≤ m → Mem p m i 0
  | z : Mem p 0 0 1
  | spike (k : Nat) (hk : 0 < k) :
      Mem p (-(size p k : Rat)) (orient k (2 * ↑(size p k))) ((↑(p ^ k : Nat) : Rat)⁻¹)
  | add {m i d n j e : Rat} :
      Mem p m i d → Mem p n j e → Mem p (m + n) (i + j) (d + e)

variable {p k l : Nat} {m i d n j e : Rat}

private theorem cast_pow_pos (hp : 2 ≤ p) (k : Nat) : 0 < (↑(p ^ k : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.pow_pos (by omega))

theorem Mem.nonneg (hp : 2 ≤ p) (h : Mem p m i d) : 0 ≤ d := by
  induction h with
  | cone => exact Rat.le_refl
  | z => decide
  | spike k _ => exact Rat.le_of_lt (Rat.inv_pos.mpr (cast_pow_pos hp k))
  | add _ _ h₁ h₂ => grind

/-- The total loss allowed in either linear functional m+i or m-i for
a monomial of degree one using indices at most k. -/
private def loss (p k : Nat) : Nat := 3 * p ^ k * size p k

private theorem size_step (hp : 2 ≤ p) (k : Nat) :
    loss p k + 1 ≤ size p (k + 1) := by
  have hpos : 0 < size p k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) ih
  have h := Nat.pow_le_pow_right (show 0 < p by omega) (show k ≤ k+1 by omega)
  have h₁ := Nat.mul_le_mul_right (size p k) h
  have h₂ := Nat.mul_pos (Nat.pow_pos (show 0 < p by omega) (n := k)) hpos
  rw [loss, size, Nat.mul_assoc, Nat.mul_assoc]
  omega

private theorem size_le_loss (hp : 2 ≤ p) (k : Nat) : size p k ≤ loss p k :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))

private theorem loss_mono (hp : 2 ≤ p) (hkl : k ≤ l) : loss p k ≤ loss p l := by
  induction hkl with
  | refl => exact Nat.le_refl _
  | @step l _ ih =>
    change loss p k ≤ loss p (l+1)
    have := size_step hp l
    have := size_le_loss hp (l+1)
    omega

/-- The largest sparse index k in a nonempty sum supplies two estimates.
Arbitrary signs lose at most loss(k) times the degree. The sign selected by k
sees a contribution of at least size(k), with only smaller indices contributing
to the loss. -/
private structure Bound (p k : Nat) (m i d : Rat) : Prop where
  pos : 0 < k
  degree : 0 ≤ d
  weak : ∀ l, -(loss p k : Rat) * d ≤ m + orient l i
  strong : ↑(size p k) - (loss p (k-1) : Rat) * d ≤ m + orient k i

private theorem orient_add (k : Nat) (i j : Rat) :
    orient k (i+j) = orient k i + orient k j := by
  unfold orient
  split <;> grind

private theorem Bound.spike (hp : 2 ≤ p) (hk : 0 < k) :
    Bound p k (-(size p k : Rat)) (orient k (2 * ↑(size p k))) ((↑(p ^ k : Nat) : Rat)⁻¹) := by
  have hpow := cast_pow_pos hp k
  have hsize := Rat.natCast_nonneg (a := size p k)
  have hdeg := Rat.le_of_lt (Rat.inv_pos.mpr hpow)
  refine ⟨hk, hdeg, ?_, ?_⟩
  · intro l
    have heq := Rat.mul_inv_cancel (↑(p^k : Nat) : Rat) (by grind)
    have hval :
        (loss p k : Rat) * ((↑(p ^ k : Nat) : Rat)⁻¹) = 3 * (size p k : Rat) := by
      unfold loss
      rw [Rat.natCast_mul, Rat.natCast_mul]
      grind
    unfold orient
    split <;> split <;> grind
  · have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := loss p (k-1))) hdeg
    unfold orient
    split <;> grind

private theorem Bound.add_of_le (hp : 2 ≤ p) (hkl : k ≤ l)
    (a : Bound p k m i d) (b : Bound p l n j e) :
    Bound p l (m+n) (i+j) (d+e) := by
  have hd := a.degree
  have he := b.degree
  refine ⟨b.pos, by grind, ?_, ?_⟩
  · intro q
    rw [orient_add]
    have h₁ := a.weak q
    have h₂ := b.weak q
    have h₃ := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (loss_mono hp hkl)) hd
    grind
  · rw [orient_add]
    have h₂ := b.strong
    by_cases h : k = l
    · subst k
      have h₁ := a.strong
      have h₃ := Rat.natCast_nonneg (a := size p l)
      grind
    · have h₁ := a.weak l
      have h₃ := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (loss_mono hp (show k ≤ l-1 by omega))) hd
      grind

private theorem Bound.add_cone (a : Bound p k m i d)
    (hj : -n ≤ j) (hj' : j ≤ n) : Bound p k (m+n) (i+j) (d+0) := by
  have hd := a.degree
  refine ⟨a.pos, by grind, ?_, ?_⟩
  · intro l
    rw [orient_add]
    have h₁ := a.weak l
    have h₂ : 0 ≤ n + orient l j := by unfold orient; split <;> grind
    grind
  · rw [orient_add]
    have h₁ := a.strong
    have h₂ : 0 ≤ n + orient k j := by unfold orient; split <;> grind
    grind

private theorem classification (hp : 2 ≤ p) (h : Mem p m i d) :
    1 ≤ d ∨ (d = 0 ∧ -m ≤ i ∧ i ≤ m) ∨ ∃ k, Bound p k m i d := by
  induction h with
  | cone _ _ hi hi' => exact .inr (.inl ⟨rfl, hi, hi'⟩)
  | z => exact .inl Rat.le_refl
  | spike k hk => exact .inr (.inr ⟨k, Bound.spike hp hk⟩)
  | @add m i d n j e h₁ h₂ ih₁ ih₂ =>
    have hd := h₁.nonneg hp
    have he := h₂.nonneg hp
    by_cases hde : 1 ≤ d + e
    · exact .inl hde
    right
    rcases ih₁ with h | ⟨rfl, hi, hi'⟩ | ⟨k, a⟩
    · grind
    · rcases ih₂ with h | ⟨rfl, hj, hj'⟩ | ⟨l, b⟩
      · grind
      · left; grind
      · rw [Rat.add_comm m, Rat.add_comm i, Rat.add_comm (0:Rat)]
        exact .inr ⟨l, b.add_cone hi hi'⟩
    · right
      rcases ih₂ with h | ⟨rfl, hj, hj'⟩ | ⟨l, b⟩
      · grind
      · exact ⟨k, a.add_cone hj hj'⟩
      · by_cases hkl : k ≤ l
        · exact ⟨l, a.add_of_le hp hkl b⟩
        · rw [Rat.add_comm m, Rat.add_comm i, Rat.add_comm d]
          exact ⟨k, b.add_of_le hp (by omega) a⟩

/-- In every strictly intermediate degree, cancelling the X exponent
requires strictly positive P exponent, at least one. -/
theorem missing_root_bound (hp : 2 ≤ p) (h : Mem p m 0 d) (hd : 0 < d) (hd' : d < 1) :
    1 ≤ m := by
  rcases classification hp h with h | ⟨h, _⟩ | ⟨k, a⟩
  · grind
  · grind
  have hk := a.pos
  have hsize := size_step hp (k-1)
  rw [Nat.sub_add_cancel hk] at hsize
  have hc := Rat.natCast_le_natCast.mpr hsize
  rw [Rat.natCast_add] at hc
  have hw := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hd')
    (Rat.natCast_nonneg (a := loss p (k-1)))
  have hs := a.strong
  have ho : orient k 0 = 0 := by unfold orient; split <;> grind
  rw [ho] at hs
  grind


/-- Simultaneous exponent triples, now including the second chart coordinates. -/
def Admissible (p : Nat) (m n i j d : Rat) : Prop :=
  Mem p m i d ∧ Mem p n j d

theorem Admissible.add {m' n' i' j' : Rat} (a : Admissible p m n i j d)
    (b : Admissible p m' n' i' j' e) :
    Admissible p (m+m') (n+n') (i+i') (j+j') (d+e) :=
  ⟨a.1.add b.1, a.2.add b.2⟩

theorem z_admissible (p : Nat) : Admissible p 0 0 0 0 1 :=
  ⟨.z, .z⟩

/-- The coefficient block of X^0 Y^0 Z^(1/p) has a factor of both P and Q. -/
theorem root_coefficient_bound (hp : 2 ≤ p) (h : Admissible p m n 0 0 (p : Rat)⁻¹) :
    1 ≤ m ∧ 1 ≤ n := by
  have h₁ : 1 < (p : Rat) := by
    simpa using Rat.natCast_lt_natCast.mpr (show 1 < p by omega)
  have hd := Rat.inv_pos.mpr (show 0 < (p : Rat) by grind)
  have he := Rat.mul_inv_cancel (p : Rat) (by grind)
  have hc := Rat.mul_lt_mul_of_pos_right h₁ hd
  have hd' : (p : Rat)⁻¹ < 1 := by grind
  exact ⟨missing_root_bound hp h.1 hd hd', missing_root_bound hp h.2 hd hd'⟩

theorem root_not_admissible (hp : 2 ≤ p) : ¬ Admissible p 0 0 0 0 (p : Rat)⁻¹ := by
  intro h
  have := (root_coefficient_bound hp h).1
  grind

/-! ## Clearing p-power denominators -/

theorem InGrid.of_nat (p a : Nat) : InGrid p ↑a :=
  ⟨0, (a:Int), by simp [Rat.intCast_natCast]⟩

theorem InGrid.sub (hx : InGrid p m) (hy : InGrid p n) : InGrid p (m-n) := by
  obtain ⟨a, x, hx⟩ := hx
  obtain ⟨b, y, hy⟩ := hy
  refine ⟨a+b, x * ↑(p^b : Nat) - y * ↑(p^a : Nat), ?_⟩
  rw [Nat.pow_add, Rat.natCast_mul, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul,
    Rat.intCast_natCast, Rat.intCast_natCast, ← hx, ← hy]
  grind

theorem InGrid.neg (hx : InGrid p m) : InGrid p (-m) := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  rw [show -m = 0-m by grind]
  exact hz.sub hx

theorem InGrid.add (hx : InGrid p m) (hy : InGrid p n) : InGrid p (m + n) := by
  rw [show m + n = m - -n by grind]
  exact hx.sub hy.neg

private theorem twice_nat (p N : Nat) : InGrid p (2 * (N:Rat)) := by
  simpa using InGrid.of_nat p (2*N)

private theorem oriented_twice_nat (p N q : Nat) :
    InGrid p (orient q (2 * (N:Rat))) := by
  unfold orient
  split
  · exact twice_nat p N
  · exact (twice_nat p N).neg

theorem Mem.grid (h : Mem p m i d) : InGrid p m ∧ InGrid p i := by
  induction h with
  | cone hm hi _ _ => exact ⟨hm, hi⟩
  | z =>
    have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
    exact ⟨hz, hz⟩
  | spike k _ => exact ⟨(InGrid.of_nat p _).neg, oriented_twice_nat p _ k⟩
  | add _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩

theorem Mem.zero_iff (hp : 2 ≤ p) :
    Mem p m i 0 ↔ InGrid p m ∧ InGrid p i ∧ -m ≤ i ∧ i ≤ m := by
  constructor
  · intro h
    refine ⟨h.grid.1, h.grid.2, ?_⟩
    rcases classification hp h with h | ⟨_, h⟩ | ⟨k, a⟩
    · grind
    · exact h
    · have h₁ := a.weak 0
      have h₂ := a.weak 1
      simp [orient] at h₁ h₂
      grind
  · rintro ⟨hm, hi, h₁, h₂⟩
    exact .cone hm hi h₁ h₂

theorem Degree.add (hd : Degree p d) (he : Degree p e) : Degree p (d+e) := by
  obtain ⟨a, x, hx⟩ := hd
  obtain ⟨b, y, hy⟩ := he
  refine ⟨a+b, x * p^b + y * p^a, ?_⟩
  rw [Nat.pow_add, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
    ← hx, ← hy]
  grind

theorem Mem.degree (hp : 2 ≤ p) (h : Mem p m i d) : Degree p d := by
  induction h with
  | cone => exact ⟨0, 0, by simp⟩
  | z => exact ⟨0, 1, by simp⟩
  | spike k _ =>
    have := cast_pow_pos hp k
    exact ⟨k, 1, by rw [Rat.inv_mul_cancel _ (by grind)]; simp⟩
  | add _ _ h₁ h₂ => exact h₁.add h₂

private theorem Mem.copies (h : Mem p m i d) (a : Nat) :
    Mem p (↑a * m) (↑a * i) (↑a * d) := by
  induction a with
  | zero =>
    have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
    simpa using (Mem.cone hz hz (by decide) (by decide))
  | succ a ih =>
    rw [Rat.natCast_add, Rat.add_mul, Rat.add_mul, Rat.add_mul]
    simpa using ih.add h

/-- For all sufficiently large k, the degree d is an integer multiple of p^(-k). -/
theorem Degree.clear (hd : Degree p d) :
    ∃ k : Nat, ∀ l : Nat, k ≤ l → ∃ a : Nat, d * (↑(p^l : Nat) : Rat) = ↑a := by
  obtain ⟨k, x, hx⟩ := hd
  refine ⟨k, ?_⟩
  intro l hl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  exact ⟨x * p^j, by rw [Nat.pow_add, Rat.natCast_mul, ← Rat.mul_assoc, hx, Rat.natCast_mul]⟩

private theorem size_ge (hp : 2 ≤ p) (k : Nat) : k ≤ size p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h₁ := size_step hp k
    have h₂ := size_le_loss hp k
    change k + 1 ≤ size p (k+1)
    omega

/-- Each sufficiently late spike can be multiplied to exactly the chosen
positive degree with radial exponent of magnitude at least its index. -/
theorem shifts_at_degree (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d) :
    ∃ k : Nat, ∀ l : Nat, k ≤ l → ∃ N : Nat, l ≤ N ∧
      Mem p (-(N:Rat)) (orient l (2 * ↑N)) d := by
  obtain ⟨k, h⟩ := hd.clear
  refine ⟨k+1, ?_⟩
  intro l hl
  obtain ⟨a, ha⟩ := h l (by omega)
  have hpw := cast_pow_pos hp l
  have hapos : 0 < a := by
    apply Rat.natCast_pos.mp
    rw [← ha]
    exact Rat.mul_pos hd' hpw
  refine ⟨a * size p l, Nat.le_trans (size_ge hp l) (Nat.le_mul_of_pos_left _ hapos), ?_⟩
  have hmem := (Mem.spike (p:=p) l (by omega)).copies a
  have hv : (a : Rat) * (↑(p^l : Nat) : Rat)⁻¹ = d := by
    rw [← ha, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
  rw [hv] at hmem
  have hw : (a : Rat) * orient l (2 * (size p l : Rat)) =
      orient l (2 * ↑(a * size p l : Nat)) := by
    rw [Rat.natCast_mul]
    unfold orient
    split <;> grind
  have hu : (a:Rat) * -(size p l : Rat) = -(↑(a * size p l : Nat) : Rat) := by
    rw [Rat.natCast_mul]
    grind
  rwa [hu, hw] at hmem

private theorem arch_bound (x : Rat) : ∃ k : Nat, x ≤ (k : Rat) := by
  refine ⟨(x.floor + 1).toNat, Rat.le_trans (Rat.le_of_lt (Rat.lt_floor_add_one x)) ?_⟩
  rw [← Rat.intCast_natCast]
  exact Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)

/-- Either sign can be selected with arbitrarily large shift. -/
theorem unbounded_shifts (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d)
    (q : Nat) (L : Rat) :
    ∃ N : Nat, L ≤ (N : Rat) ∧ Mem p (-(N:Rat)) (orient q (2 * ↑N)) d := by
  obtain ⟨k, h⟩ := shifts_at_degree hp hd hd'
  obtain ⟨a, ha⟩ := arch_bound L
  let l := 2 * (k + a) + q % 2
  obtain ⟨N, hN, hM⟩ := h l (by unfold l; omega)
  refine ⟨N, Rat.le_trans ha (Rat.natCast_le_natCast.mpr (by unfold l at hN; omega)), ?_⟩
  have hr : l % 2 = q % 2 := by unfold l; omega
  unfold orient at hM ⊢
  rwa [hr] at hM

/-- On a chart where X to the chosen sign is bounded, the compensating
X exponent points in that direction and the compensating P exponent can be
as large as desired, with both still in the exponent grid. -/
theorem compensate (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d)
    (hm : InGrid p m) (hi : InGrid p i) (q : Nat) (L : Rat) :
    ∃ m' i' : Rat, Mem p m' i' d ∧ InGrid p (m-m') ∧ InGrid p (i-i') ∧
      L ≤ m-m' ∧ 0 ≤ orient q (i-i') := by
  obtain ⟨N, hN, hM⟩ := unbounded_shifts hp hd hd' (q+1) (max (L-m) (max i (-i)))
  refine ⟨_, _, hM, hm.sub (InGrid.of_nat p N).neg,
    hi.sub (oriented_twice_nat p N _), ?_, ?_⟩
  · grind
  · unfold orient
    split <;> split <;> grind

/-- Both shifts can be made at once, with independently specified orientations
of the X and Y factors, on each of the four outer charts. -/
theorem outer_shifts (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d)
    (hm : InGrid p m) (hn : InGrid p n) (hi : InGrid p i) (hj : InGrid p j)
    (q s : Nat) (L : Rat) :
    ∃ m' n' i' j' : Rat, Admissible p m' n' i' j' d ∧
      L ≤ m-m' ∧ L ≤ n-n' ∧ 0 ≤ orient q (i-i') ∧ 0 ≤ orient s (j-j') ∧
      InGrid p (m-m') ∧ InGrid p (n-n') ∧ InGrid p (i-i') ∧ InGrid p (j-j') := by
  obtain ⟨m', i', ha, h₁, h₂, h₃, h₄⟩ := compensate hp hd hd' hm hi q L
  obtain ⟨n', j', hb, h₅, h₆, h₇, h₈⟩ := compensate hp hd hd' hn hj s L
  exact ⟨m', n', i', j', ⟨ha, hb⟩, h₃, h₇, h₄, h₈, h₁, h₅, h₂, h₆⟩

/-- For an inner chart it suffices to move the first triple, keeping the
other pair of exponents untouched. -/
theorem Admissible.inner_shift (hp : 2 ≤ p) (h : Admissible p m n i j d) (hd : 0 < d)
    (q : Nat) (L : Rat) :
    ∃ m' i' : Rat, Admissible p m' n i' j d ∧
      InGrid p (m-m') ∧ InGrid p (i-i') ∧ L ≤ m-m' ∧ 0 ≤ orient q (i-i') := by
  obtain ⟨m', i', hm, hs⟩ :=
    compensate hp (h.1.degree hp) hd h.1.grid.1 h.1.grid.2 q L
  exact ⟨m', i', ⟨hm, h.2⟩, hs⟩

/-- Clearing an arbitrary pair of grid exponents at positive degree by a
sufficiently large integral power of P. -/
theorem clear_pole (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d)
    (hm : InGrid p m) (hi : InGrid p i) :
    ∃ a : Nat, Mem p (m + ↑a) i d := by
  obtain ⟨m', i', hM, hu, hv, _, _⟩ := compensate hp hd hd' hm hi 0 0
  obtain ⟨a, ha⟩ := arch_bound (max ((i-i')-(m-m')) (-(i-i')-(m-m')))
  have hcone := Mem.cone (hu.add (InGrid.of_nat p a)) hv (by grind) (by grind)
  have h := hM.add hcone
  refine ⟨a, ?_⟩
  rwa [show m' + (m-m' + ↑a) = m + ↑a by grind,
    show i' + (i-i') = i by grind, Rat.add_zero] at h

/-- Every monomial of positive degree in the comparison algebra becomes
admissible after multiplication by P^a Q^b for some natural a and b. -/
theorem clear_both_poles (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d)
    (hm : InGrid p m) (hn : InGrid p n) (hi : InGrid p i) (hj : InGrid p j) :
    ∃ a b : Nat, Admissible p (m + ↑a) (n + ↑b) i j d := by
  obtain ⟨a, ha⟩ := clear_pole hp hd hd' hm hi
  obtain ⟨b, hb⟩ := clear_pole hp hd hd' hn hj
  exact ⟨a, b, ha, hb⟩

/-- Given a positive degree, one can subtract any prescribed integral power
of P from m, compensating by a natural power of X to the chosen sign.
In particular taking N = 0 avoids all fractional remainder estimates. -/
theorem integral_shift (hp : 2 ≤ p) (hd : Degree p d) (hd' : 0 < d)
    (hm : InGrid p m) (hi : InGrid p i) (s : Bool) (N : Nat) :
    ∃ k : Nat, Mem p (m - ↑N) (i - ↑k * (if s then (1:Rat) else -1)) d := by
  let l : Nat := if s then 1 else 0
  obtain ⟨D, hD, hM⟩ :=
    unbounded_shifts hp hd hd' l (max ((N:Rat) - m + i) ((N:Rat) - m - i))
  have hC := Mem.cone ((hm.add (InGrid.of_nat p D)).sub (InGrid.of_nat p N)) hi
    (by grind) (by grind)
  have h := hC.add hM
  have hw : i + orient l (2 * (D:Rat)) =
      i - (↑(2*D : Nat) : Rat) * (if s then (1:Rat) else -1) := by
    rw [Rat.natCast_mul]
    cases s <;> simp [l, orient] <;> grind
  refine ⟨2*D, ?_⟩
  rwa [hw, show m + ↑D - ↑N + -(D:Rat) = m - ↑N by grind, Rat.zero_add] at h

end LocalPerfectoid.Sparse
