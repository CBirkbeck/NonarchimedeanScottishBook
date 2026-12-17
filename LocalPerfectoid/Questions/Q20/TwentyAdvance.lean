module

public import LocalPerfectoid.Questions.Q20.CollisionLattice
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic.Ring

/-!
# A one-element criterion for simultaneous root approximation

Let S be a power-root-closed lattice with topologically nilpotent unit t in
the ambient ring, and write π = t^p. Assume π^p divides p. If bounded elements
of each radical ideal admit p-th roots in the same ideal modulo π^p, the
closures of radical ideals are radical and sums of closed radical ideals are
closed radical. The argument works even when p is a zero divisor.

The quantitative step is to replace simultaneous bounded elements b in I and
c in J agreeing modulo π^p by a common element of I ∩ J modulo π.
-/

@[expose] public section
open Set Filter Topology
namespace ScottishTwenty.Collision

variable {R : Type*} [CommRing R] {p : ℕ}

structure RootLattice (R : Type*) [CommRing R] (p : ℕ) where
  S : Subring R
  t : R
  ht : t ∈ S
  unit : IsUnit t
  prime : p.Prime
  div : ∃ z ∈ S, (p : R) = t ^ (p * p) * z
  root : ∀ x : R, x ^ p ∈ S → x ∈ S

namespace RootLattice

variable (D : RootLattice R p)

/-- Congruence to zero modulo t^n S, computed in the ambient ring. -/
def E (n : ℕ) (x : R) := ∃ z ∈ D.S, x = D.t ^ n * z

/-- Approximate Frobenius surjectivity within one ideal. -/
def Lifts (I : Ideal R) :=
  ∀ x ∈ D.S, x ∈ I → ∃ y ∈ D.S, y ∈ I ∧ D.E (p * p) (x - y ^ p)

variable {D} {n m : ℕ} {x y : R} {I J : Ideal R}

theorem E.down (h : D.E n x) (hm : m ≤ n) : D.E m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨_, D.S.mul_mem (D.S.pow_mem D.ht k) hz, by rw [pow_add, mul_assoc]⟩

theorem E.mem (h : D.E n x) : x ∈ D.S := by
  obtain ⟨z, hz, rfl⟩ := h
  exact D.S.mul_mem (D.S.pow_mem D.ht n) hz

theorem E.add (h : D.E n x) (g : D.E n y) : D.E n (x + y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨_, D.S.add_mem ha hb, (mul_add ..).symm⟩

theorem E.sub (h : D.E n x) (g : D.E n y) : D.E n (x - y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨_, D.S.sub_mem ha hb, (mul_sub ..).symm⟩

theorem E.trans {z : R} (h : D.E n (x - y)) (g : D.E n (y - z)) :
    D.E n (x - z) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem E.mul (h : D.E n x) (g : y ∈ D.S) : D.E n (y * x) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨_, D.S.mul_mem g ha, mul_left_comm ..⟩

theorem E.cancel (h : D.E (n + m) (D.t ^ n * x)) : D.E m x := by
  obtain ⟨z, hz, he⟩ := h
  rw [pow_add, mul_assoc] at he
  exact ⟨_, hz, ((D.unit.pow _).mul_right_inj.mp he)⟩

theorem E.pow_root (h : D.E (n * p) (x ^ p)) : D.E n x := by
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨y, rfl⟩ := (D.unit.pow n).dvd (a := x)
  rw [mul_pow, pow_mul] at he
  refine ⟨y, D.root y ?_, rfl⟩
  rwa [((D.unit.pow n).pow p).mul_right_inj.mp he]

theorem frob_sub (hx : x ∈ D.S) (hy : y ∈ D.S) :
    D.E (p * p) (x ^ p - y ^ p - (x - y) ^ p) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq D.prime
    (⟨x - y, D.S.sub_mem hx hy⟩ : D.S) (⟨y, hy⟩ : D.S)
  have he := congrArg (fun a : D.S ↦ (a : R)) hr
  simp only [Subring.coe_add, Subring.coe_pow, Subring.coe_mul, Subring.coe_natCast,
    sub_add_cancel] at he
  obtain ⟨z, hz, hp⟩ := D.div
  refine ⟨_, D.S.mul_mem (D.S.mul_mem (D.S.mul_mem hz (D.S.sub_mem hx hy)) hy) r.2, ?_⟩
  rw [he, hp]
  ring

theorem close_roots (hx : x ∈ D.S) (hy : y ∈ D.S)
    (h : D.E (p * p) (x ^ p - y ^ p)) : D.E p (x - y) := by
  apply E.pow_root
  simpa only [sub_sub_cancel] using h.sub (frob_sub hx hy)

/-- Cancel the common leading part by a single mixed monomial in approximate roots. -/
theorem overlap (hI : D.Lifts I) (hJ : D.Lifts J) (hx : x ∈ D.S) (hy : y ∈ D.S)
    (hi : x ∈ I) (hj : y ∈ J) (h : D.E (p * p) (x - y)) :
    ∃ z ∈ I ⊓ J, D.E p (x - z) ∧ D.E p (y - z) := by
  obtain ⟨a, ha, hai, hea⟩ := hI x hx hi
  obtain ⟨b, hb, hbj, heb⟩ := hJ y hy hj
  have hg : D.E (p * p) (a ^ p - b ^ p) := by
    simpa only [sub_sub_sub_cancel_left] using (h.trans heb).sub hea
  have hpow := D.S.pow_mem ha (p - 1)
  have he : D.E p (a ^ p - a ^ (p - 1) * b) := by
    have hm := (close_roots ha hb hg).mul hpow
    rw [mul_sub, ← pow_succ, Nat.sub_add_cancel D.prime.pos] at hm
    exact hm
  have hp : p ≤ p * p := Nat.le_mul_of_pos_left p D.prime.pos
  have hf := (hea.down hp).trans he
  refine ⟨_, ⟨I.mul_mem_right b (I.pow_mem_of_mem hai _ (Nat.sub_pos_of_lt D.prime.one_lt)),
    J.mul_mem_left _ hbj⟩, hf, ?_⟩
  simpa only [sub_sub_sub_cancel_left] using hf.sub (h.down hp)

def loss (p : ℕ) := (p - 1) * p

theorem loss_add (hp : 0 < p) : p + loss p = p * p := by
  unfold loss
  rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]

def Splits (D : RootLattice R p) (I J : Ideal R) (x : R) :=
  ∃ a ∈ D.S, a ∈ I ∧ ∃ b ∈ D.S, b ∈ J ∧ a - b = x

theorem shrink (hI : D.Lifts I) (hJ : D.Lifts J) (hx : D.E (loss p) x)
    (h : D.Splits I J (D.t ^ p * x)) : D.Splits I J x := by
  obtain ⟨a, ha, hai, b, hb, hbj, he⟩ := h
  have hdiff : D.E (p * p) (a - b) := by
    obtain ⟨z, hz, hz'⟩ := hx
    exact ⟨_, hz, by rw [he, hz', ← mul_assoc, ← pow_add, loss_add D.prime.pos]⟩
  obtain ⟨z, hz, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := overlap hI hJ ha hb hai hbj hdiff
  refine ⟨u, hu, ?_, v, hv, ?_, ?_⟩
  · rw [← I.unit_mul_mem_iff_mem (D.unit.pow p), ← hu']
    exact I.sub_mem hai hz.1
  · rw [← J.unit_mul_mem_iff_mem (D.unit.pow p), ← hv']
    exact J.sub_mem hbj hz.2
  · rw [← (D.unit.pow p).mul_right_inj, mul_sub, ← hu', ← hv', sub_sub_sub_cancel_right, he]

variable [UniformSpace R] [IsTopologicalRing R]

def Adic (D : RootLattice R p) :=
  (𝓝 (0 : R)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ {x | D.E n x})

omit [IsTopologicalRing R] in
theorem Adic.tendsto (hd : D.Adic) {f : ℕ → R} (h : ∀ n, D.E n (f n)) :
    Tendsto f atTop (𝓝 0) := by
  apply hd.tendsto_right_iff.mpr
  intro n _
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (h m).down hm

theorem Adic.scale (hd : D.Adic) (x : R) : ∀ᶠ n : ℕ in atTop, D.t ^ n * x ∈ D.S := by
  have ht : Tendsto (fun n : ℕ ↦ D.t ^ n) atTop (𝓝 0) :=
    hd.tendsto fun n ↦ ⟨_, D.S.one_mem, (mul_one _).symm⟩
  have h : Tendsto (fun n : ℕ ↦ D.t ^ n * x) atTop (𝓝 0) := by
    simpa using ht.mul (tendsto_const_nhds (x := x))
  apply h.eventually
  exact hd.mem_iff.mpr ⟨0, trivial, fun _ h ↦ E.mem h⟩

theorem Adic.approx (hd : D.Adic) (hx : x ∈ I.closure) (n : ℕ) :
    ∃ y ∈ I, D.E n (x - y) := by
  have hc : Tendsto (fun y ↦ x - y) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous
      (fun y ↦ x - y) from continuous_const.sub continuous_id).tendsto x
  have hn : {y | D.E n (x - y)} ∈ 𝓝 x :=
    hc (hd.mem_iff.mpr ⟨n, trivial, Set.Subset.rfl⟩)
  obtain ⟨y, hy, hI⟩ := mem_closure_iff_nhds.mp hx _ hn
  exact ⟨y, hI, hy⟩

theorem Adic.bounded_split (hd : D.Adic) (hI : D.Lifts I) (hJ : D.Lifts J)
    (hx : D.E (loss p) x) (hm : x ∈ I ⊔ J) : D.Splits I J x := by
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨n, hna, hnb⟩ := ((hd.scale a).and (hd.scale b)).exists
  let u := D.t ^ ((p - 1) * n)
  have hu : u ∈ D.S := D.S.pow_mem D.ht _
  have hh : D.Splits I J (D.t ^ (p * n) * x) := by
    have he' : p * n = (p - 1) * n + n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel D.prime.pos]
    refine ⟨_, D.S.mul_mem hu hna, I.mul_mem_left u (I.mul_mem_left _ ha), _,
      D.S.neg_mem (D.S.mul_mem hu hnb), J.neg_mem (J.mul_mem_left u (J.mul_mem_left _ hb)), ?_⟩
    rw [sub_neg_eq_add, ← mul_add, ← mul_add, he, ← mul_assoc, he', pow_add]
  clear hna hnb hu u
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    apply ih
    apply shrink hI hJ (hx.mul (D.S.pow_mem D.ht (p * n)))
    rwa [← mul_assoc, ← pow_add, add_comm, ← Nat.mul_succ]

theorem Adic.small_split (hd : D.Adic) (hI : D.Lifts I) (hJ : D.Lifts J)
    (hx : D.E (n + loss p) x) (hm : x ∈ I ⊔ J) :
    ∃ a ∈ I, D.E n a ∧ a - x ∈ J := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [pow_add, mul_assoc] at hm ⊢
  have hm' := ((I ⊔ J : Ideal R).unit_mul_mem_iff_mem (D.unit.pow n)).mp hm
  obtain ⟨a, ha, hai, b, _, hbj, he⟩ := hd.bounded_split hI hJ ⟨z, hz, rfl⟩ hm'
  refine ⟨_, I.mul_mem_left (D.t ^ n) hai, ⟨a, ha, rfl⟩, ?_⟩
  rw [← mul_sub, ← he, sub_sub_cancel]
  exact J.mul_mem_left _ hbj

theorem Adic.close_sum [IsUniformAddGroup R] [NonarchimedeanAddGroup R] [CompleteSpace R]
    (hd : D.Adic) (hI : D.Lifts I) (hJ : D.Lifts J)
    (hi : IsClosed (I : Set R)) (hj : IsClosed (J : Set R)) :
    IsClosed ((I ⊔ J : Ideal R) : Set R) := by
  suffices (I ⊔ J : Ideal R).closure ≤ I ⊔ J from
    (show closure ((I ⊔ J : Ideal R) : Set R) = _ from Set.Subset.antisymm this subset_closure) ▸
      isClosed_closure
  intro x hx
  choose z hz he using fun n ↦ hd.approx hx (n + loss p)
  have hstep (n : ℕ) : ∃ a ∈ I, D.E n a ∧ a - (z (n + 1) - z n) ∈ J := by
    apply hd.small_split hI hJ _ ((I ⊔ J : Ideal R).sub_mem (hz _) (hz _))
    simpa only [sub_sub_sub_cancel_left] using
      (he n).sub ((he (n + 1)).down (show n + loss p ≤ n + 1 + loss p by omega))
  choose a ha ha' ha'' using hstep
  obtain ⟨u, hu, v, hv, hz₀⟩ := Submodule.mem_sup.mp (hz 0)
  let f (n : ℕ) := u + ∑ k ∈ Finset.range n, a k
  have hdiff (n : ℕ) : f (n + 1) - f n = a n := by
    simp [f, Finset.sum_range_succ]
  have hc : CauchySeq f := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    exact hd.tendsto fun n ↦ by rw [hdiff]; exact ha' n
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hyi : y ∈ I := hi.mem_of_tendsto hy (Eventually.of_forall fun n ↦
    I.add_mem hu (I.sum_mem fun k _ ↦ ha k))
  have hg (n) : f n - z n ∈ J := by
    induction n with
    | zero => simpa [f, ← hz₀] using J.neg_mem hv
    | succ n ih =>
      have hm := J.add_mem ih (ha'' n)
      rw [← hdiff n] at hm
      convert hm using 1
      ring
  have htz : Tendsto z atTop (𝓝 x) := by
    have h0 : Tendsto (fun n ↦ x - z n) atTop (𝓝 0) :=
      hd.tendsto fun n ↦ (he n).down (Nat.le_add_right ..)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := x)).sub h0
  have hyj : y - x ∈ J := hj.mem_of_tendsto (hy.sub htz) (Eventually.of_forall hg)
  exact Submodule.mem_sup.mpr ⟨_, hyi, _, J.neg_mem hyj, by rw [← sub_eq_add_neg, sub_sub_cancel]⟩

/-- One digit of approximation in an ideal forces the closure to be radical. -/
theorem Adic.radical_of_step (hd : D.Adic) (I : Ideal R)
    (h : ∀ x ∈ D.S, x ^ p ∈ I.closure → ∃ y ∈ I, D.E 1 (x - y)) : I.closure.IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt p D.prime.one_lt]
  have aux (x : R) (hx : x ∈ D.S) (hm : x ^ p ∈ I.closure) (n : ℕ) :
      ∃ y ∈ I, D.E n (x - y) := by
    induction n generalizing x with
    | zero =>
      exact ⟨0, I.zero_mem, _, hx, by rw [pow_zero, one_mul, sub_zero]⟩
    | succ n ih =>
      obtain ⟨y, hy, z, hz, he⟩ := h x hx hm
      rw [pow_one] at he
      have hh : z ^ p ∈ I.closure := by
        rw [← I.closure.unit_mul_mem_iff_mem (D.unit.pow p), ← mul_pow, ← he,
          ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub,
          Ideal.Quotient.eq_zero_iff_mem.mpr (show y ∈ I.closure from subset_closure hy),
          sub_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact hm
      obtain ⟨a, ha, b, hb, hz'⟩ := ih z hz hh
      refine ⟨_, I.add_mem hy (I.mul_mem_left D.t ha), _, hb, ?_⟩
      rw [← sub_sub, he, ← mul_sub, hz', pow_succ', mul_assoc]
  intro x hx
  obtain ⟨m, hm⟩ := (hd.scale x).exists
  rw [← I.closure.unit_mul_mem_iff_mem (D.unit.pow m)]
  have hpow : (D.t ^ m * x) ^ p ∈ I.closure := by
    rw [mul_pow]
    exact I.closure.mul_mem_left _ hx
  choose f hf hf' using aux _ hm hpow
  have h0 : Tendsto (fun n ↦ D.t ^ m * x - f n) atTop (𝓝 0) := hd.tendsto hf'
  have ht : Tendsto f atTop (𝓝 (D.t ^ m * x)) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := D.t ^ m * x)).sub h0
  exact mem_closure_of_tendsto ht (Eventually.of_forall hf)

theorem Adic.radical_closure (hd : D.Adic) (hI : D.Lifts I) : I.closure.IsRadical := by
  apply hd.radical_of_step
  intro x hx hm
  obtain ⟨a, ha, he⟩ := hd.approx hm (p * p)
  have has : a ∈ D.S := by
    simpa only [sub_sub_cancel] using D.S.sub_mem (D.S.pow_mem hx p) he.mem
  obtain ⟨b, hb, hbi, hb'⟩ := hI a has ha
  exact ⟨_, hbi, (close_roots hx hb (he.trans hb')).down D.prime.pos⟩

theorem Adic.radical_sum_closure (hd : D.Adic) (hI : D.Lifts I) (hJ : D.Lifts J) :
    (I ⊔ J : Ideal R).closure.IsRadical := by
  apply hd.radical_of_step
  intro x hx hm
  obtain ⟨a, ha, he⟩ := hd.approx hm (p * p)
  have has : a ∈ D.S := by
    simpa only [sub_sub_cancel] using D.S.sub_mem (D.S.pow_mem hx p) he.mem
  obtain ⟨b, hb, hbi, c, hc, hcj, hbc⟩ := hd.bounded_split hI hJ
    (show D.E (loss p) (D.t ^ loss p * a) from ⟨_, has, rfl⟩)
    ((I ⊔ J : Ideal R).mul_mem_left _ ha)
  obtain ⟨u, hu, hui, hb'⟩ := hI b hb hbi
  obtain ⟨v, hv, hvj, hc'⟩ := hJ c hc hcj
  have hs : D.E (p * p) (b - c - (u - v) ^ p) := by
    apply E.trans _ (frob_sub hu hv)
    simpa only [sub_sub_sub_comm b] using hb'.sub hc'
  rw [hbc] at hs
  have h₁ := he.mul (D.S.pow_mem D.ht (loss p))
  rw [mul_sub, show D.t ^ loss p * x ^ p = (D.t ^ (p - 1) * x) ^ p by
    rw [mul_pow, loss, pow_mul]] at h₁
  have h₂ := close_roots (D.S.mul_mem (D.S.pow_mem D.ht _) hx)
    (D.S.sub_mem hu hv) (h₁.trans hs)
  obtain ⟨w, hw⟩ := (D.unit.pow (p - 1)).dvd (a := u - v)
  refine ⟨w, ?_, ?_⟩
  · rw [← (I ⊔ J : Ideal R).unit_mul_mem_iff_mem (D.unit.pow (p - 1)), ← hw]
    exact Submodule.mem_sup.mpr ⟨_, hui, _, J.neg_mem hvj, (sub_eq_add_neg ..).symm⟩
  · apply E.cancel (n := p - 1)
    rw [Nat.sub_add_cancel D.prime.pos, mul_sub, ← hw]
    exact h₂

theorem Adic.lattice [IsUniformAddGroup R] [NonarchimedeanAddGroup R] [CompleteSpace R]
    (hd : D.Adic) (h : ∀ I : Ideal R, I.IsRadical → D.Lifts I) :
    LatticeProperties R := by
  refine ⟨fun I ↦ ⟨isClosed_closure, hd.radical_closure (h _ I.radical_isRadical)⟩, ?_⟩
  intro I J hi hri hj hrj
  have hc := hd.close_sum (h _ hri) (h _ hrj) hi hj
  have hr := hd.radical_sum_closure (h _ hri) (h _ hrj)
  rw [Ideal.closure_eq_of_isClosed _ hc] at hr
  exact ⟨hc, hr⟩

omit [IsTopologicalRing R] [UniformSpace R] in
theorem E.iterate_root {k : ℕ} (h : D.E (n * p ^ k) (x ^ (p ^ k))) : D.E n x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul, ← Nat.mul_assoc] at h
    exact ih h.pow_root

omit [IsTopologicalRing R] [UniformSpace R] in
theorem E.power (h : D.E n x) (m : ℕ) : D.E (n * m) (x ^ m) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨_, D.S.pow_mem hz _, by rw [pow_mul, mul_pow]⟩

omit [IsTopologicalRing R] [UniformSpace R] in
theorem frob_add (hx : x ∈ D.S) (hy : y ∈ D.S) :
    D.E (p * p) (x ^ p + y ^ p - (x + y) ^ p) := by
  have h := frob_sub (D.S.add_mem hx hy) hy
  rw [add_sub_cancel_right] at h
  have hz : D.E (p * p) (0 : R) := ⟨0, D.S.zero_mem, (mul_zero _).symm⟩
  convert hz.sub h using 1
  ring

/-- One digit of Frobenius approximation with a power in the input ideal. -/
def OneDigit (D : RootLattice R p) :=
  ∀ f ∈ D.S, ∃ h ∈ D.S, D.E p (f - h ^ p) ∧ ∃ d : ℕ, f ∣ h ^ d

omit [IsTopologicalRing R] [UniformSpace R] in
theorem OneDigit.lifts (hd : D.OneDigit) (hI : I.IsRadical) : D.Lifts I := by
  have aux (f : R) (hf : f ∈ D.S) (hi : f ∈ I) (n : ℕ) (hn : n ≤ p) :
      ∃ y ∈ D.S, y ∈ I ∧ D.E (p * n) (f - y ^ p) := by
    induction n generalizing f with
    | zero =>
      exact ⟨0, D.S.zero_mem, I.zero_mem, _, hf, by rw [zero_pow D.prime.ne_zero, sub_zero,
        Nat.mul_zero, pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨u, hu, ⟨r, hr, he⟩, d, c, hc⟩ := hd f hf
      have hui : u ∈ I := hI ⟨d, by rw [hc]; exact I.mul_mem_right _ hi⟩
      have hri : r ∈ I := by
        rw [← I.unit_mul_mem_iff_mem (D.unit.pow p), ← he]
        exact I.sub_mem hi (I.pow_mem_of_mem hui _ D.prime.pos)
      obtain ⟨v, hv, hvi, w, hw, hw'⟩ := ih r hr hri (Nat.le_of_succ_le hn)
      have ht := D.S.mul_mem D.ht hv
      refine ⟨_, D.S.add_mem hu ht, I.add_mem hui (I.mul_mem_left D.t hvi), ?_⟩
      refine E.trans ?_ ((frob_add hu ht).down ?_)
      · refine ⟨_, hw, ?_⟩
        rw [← sub_sub, he, mul_pow, ← mul_sub, hw', Nat.mul_succ, add_comm (p * n), pow_add,
          mul_assoc]
      · exact Nat.mul_le_mul_left _ hn
  exact fun f hf hi ↦ aux f hf hi p le_rfl

/-- The algebraic input left by the Fourier argument. The exponent `d`
may depend on the elements, and divisibility is only needed in R. -/
def PowerApproximation (D : RootLattice R p) (k : ℕ) :=
  ∀ x ∈ D.S, ∀ z ∈ D.S, ∃ h ∈ D.S,
    (∃ d : ℕ, x ^ p + p * z ∣ h ^ d) ∧
    ∃ w ∈ D.S, (h - x) ^ (p ^ k) = (p : R) * w

omit [IsTopologicalRing R] [UniformSpace R] in
theorem PowerApproximation.oneDigit {k : ℕ}
    (ha : D.PowerApproximation k) (ht : D.E (p ^ k) p)
    (hf : ∀ f ∈ D.S, ∃ x ∈ D.S, ∃ z ∈ D.S, f = x ^ p + p * z) : D.OneDigit := by
  intro f hfs
  obtain ⟨x, hx, z, hz, rfl⟩ := hf f hfs
  obtain ⟨h, hh, hd, w, hw, he⟩ := ha x hx z hz
  have h₁ : D.E 1 (h - x) := by
    apply E.iterate_root (k := k)
    rw [one_mul, he, mul_comm]
    exact ht.mul hw
  have h₂ : D.E p (h ^ p - x ^ p) := by
    have hr := (frob_sub hh hx).down (Nat.le_mul_of_pos_left p D.prime.pos)
    have he' := h₁.power p
    rw [one_mul] at he'
    simpa only [sub_add_cancel] using hr.add he'
  refine ⟨h, hh, ?_, hd⟩
  have hp : D.E p p :=
    E.down (show D.E (p * p) p from D.div) (Nat.le_mul_of_pos_left _ D.prime.pos)
  convert (hp.mul hz).sub h₂ using 1
  ring

/-- One-element approximation implies simultaneous approximation for any
finite tuple of ordered roots, without any closed-prime hypothesis. -/
theorem OneDigit.root_approximation [IsUniformAddGroup R] [NonarchimedeanAddGroup R]
    [CompleteSpace R] (hs : D.OneDigit) (hd : D.Adic) {ι α : Type*} [Fintype ι]
    (x : ι → α → R) (z : ι → R) (hz : ∀ i j, z i - z j ∈ (equations x i j).radical.closure)
    (U : Set R) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ y : ι → R, (∀ i j, y i - y j ∈ (equations x i j).radical) ∧
      ∀ i, y i - z i ∈ U :=
  root_approximation_of_lattice (hd.lattice (fun _ h ↦ hs.lifts h)) x z hz U hU h0

end RootLattice
end ScottishTwenty.Collision

open TauCeti.Perfectoid TauCeti.Huber

namespace ScottishTwenty.Collision

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R]

/-- Algebraic input on the ring of power-bounded elements. This is a
weaker conclusion than Lemma 2, allowing `d` to vary. -/
def AlgebraicApproximation (p : ℕ) (S : Type*) [CommRing S] :=
  ∃ k : ℕ, ∀ x z : S, ∃ h : S, (∃ d : ℕ, x ^ p + p * z ∣ h ^ d) ∧
    (p : S) ∣ (h - x) ^ (p ^ k)

theorem rootLattice_scales
    (ha : AlgebraicApproximation p (powerBoundedSubring R)) :
    ∃ (w : PseudoUniformizerRoots p R) (k : ℕ), ∀ m : ℕ,
    ∃ D : RootLattice R p, D.S = powerBoundedSubring R ∧ IsPseudoUniformizer D.t ∧
      D.Adic ∧ D.OneDigit ∧ D.t = w.root (k + m) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨w⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p R))
  refine ⟨w, k + 1, fun m ↦ ?_⟩
  have hu := w.isPseudoUniformizer_root (m + k + 1)
  have ht : w.root (m + k + 1) ∈ powerBoundedSubring R := by
    simpa using (w.rootPB (m + k + 1)).property
  have hdiv : w.rootPB (m + k + 1) ^ (p * p) ∣ (p : powerBoundedSubring R) := by
    rw [pow_mul, w.rootPB_succ_pow]
    exact w.rootPB_pow_dvd (m + k)
  obtain ⟨b, hb⟩ := hdiv
  let D : RootLattice R p := {
    S := powerBoundedSubring R
    t := w.root (m + k + 1)
    ht := ht
    unit := hu.isUnit
    prime := hp.out
    div := ⟨_, b.property, by
      simpa using congrArg (fun a : powerBoundedSubring R ↦ (a : R)) hb⟩
    root := fun x hx ↦ mem_powerBoundedSubring.mpr <|
      (isPowerBounded_pow_iff hp.out.ne_zero).mp (mem_powerBoundedSubring.mp hx) }
  have := IsPerfectoidTateRing.isUniform p (R := R)
  have hd : D.Adic := by
    refine (hu.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
      (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hu ht)).congr
      (fun _ ↦ Iff.rfl) fun n _ ↦ ?_
    ext x
    rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition, Set.mem_smul_set]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm
  have hprec : D.E (p ^ k) p := by
    have hl : w.rootPB (m + k + 1) ^ (p ^ k) ∣ (p : powerBoundedSubring R) := by
      rw [add_right_comm m k 1, w.rootPB_add_pow]
      exact (dvd_pow_self _ hp.out.ne_zero).trans (w.rootPB_pow_dvd (m + 1))
    obtain ⟨a, he⟩ := hl
    refine ⟨_, a.property, ?_⟩
    simpa only [Subring.coe_natCast, Subring.coe_mul, Subring.coe_pow,
      PseudoUniformizerRoots.coe_rootPB] using congrArg (fun u : powerBoundedSubring R ↦ (u : R)) he
  have happrox : D.PowerApproximation k := by
    intro x hx z hz
    obtain ⟨h, ⟨d, c, hc⟩, u, hu'⟩ := hk ⟨x, hx⟩ ⟨z, hz⟩
    refine ⟨_, h.property, ⟨d, c, ?_⟩, _, u.property, ?_⟩
    · simpa using congrArg (fun a : powerBoundedSubring R ↦ (a : R)) hc
    · simpa using congrArg (fun a : powerBoundedSubring R ↦ (a : R)) hu'
  have hf : D.OneDigit := by
    apply happrox.oneDigit hprec
    intro f hf
    obtain ⟨x, z, hz⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow
      (p := p) (R := R) ⟨f, hf⟩
    refine ⟨_, x.property, _, z.property, ?_⟩
    simpa using congrArg (fun a : powerBoundedSubring R ↦ (a : R))
      (sub_eq_iff_eq_add'.mp hz)
  exact ⟨D, rfl, hu, hd, hf, congrArg w.root (by omega : m + k + 1 = k + 1 + m)⟩

theorem rootLattice_of_power_approximation
    (ha : AlgebraicApproximation p (powerBoundedSubring R)) :
    ∃ D : RootLattice R p, D.S = powerBoundedSubring R ∧ IsPseudoUniformizer D.t ∧
      D.Adic ∧ D.OneDigit := by
  obtain ⟨_, _, h⟩ := rootLattice_scales ha
  obtain ⟨D, hS, hu, hd, hf, _⟩ := h 0
  exact ⟨D, hS, hu, hd, hf⟩

theorem lattice_of_power_approximation
    (ha : AlgebraicApproximation p (powerBoundedSubring R)) : LatticeProperties R := by
  obtain ⟨D, _, _, hd, hf⟩ := rootLattice_of_power_approximation ha
  exact hd.lattice (fun _ h ↦ hf.lifts h)

/-- With the single algebraic input on R°, the collision approximation
holds for the given perfectoid Tate ring. -/
theorem perfectoid_root_approximation
    (ha : AlgebraicApproximation p (powerBoundedSubring R)) {ι α : Type*} [Fintype ι]
    (x : ι → α → R) (z : ι → R) (hz : ∀ i j, z i - z j ∈ (equations x i j).radical.closure)
    (U : Set R) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ y : ι → R, (∀ i j, y i - y j ∈ (equations x i j).radical) ∧
      ∀ i, y i - z i ∈ U :=
  root_approximation_of_lattice (lattice_of_power_approximation ha) x z hz U hU h0

/-- The quotient part of Proposition 3, conditional on the algebraic approximation
input. Its ring of definition is the image of the original power-bounded subring. -/
theorem perfectoid_closed_radical_quotient
    (ha : AlgebraicApproximation p (powerBoundedSubring R)) (I : Ideal R) :
    let J := I.radical.closure
    letI : IsClosed (J : Set R) := isClosed_closure
    letI : UniformSpace (R ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
    letI : IsUniformAddGroup (R ⧸ J) := isUniformAddGroup_of_addCommGroup
    letI : CompleteSpace (R ⧸ J) := QuotientAddGroup.completeSpace_right R J.toAddSubgroup
    IsPerfectoidTateRing p (R ⧸ J) := by
  intro J
  let : IsClosed (J : Set R) := isClosed_closure
  let : UniformSpace (R ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (R ⧸ J) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (R ⧸ J) := QuotientAddGroup.completeSpace_right R J.toAddSubgroup
  obtain ⟨D, hS, hu, hd, hf⟩ := rootLattice_of_power_approximation ha
  have hj : J.IsRadical := hd.radical_closure (hf.lifts I.radical_isRadical)
  have := IsPerfectoidTateRing.isUniform p (R := R)
  let q := Ideal.Quotient.mk J
  let B := D.S.map q
  let P := PairOfDefinition.ofIsPseudoUniformizer D.S
    (by rw [hS]; exact isOpen_powerBoundedSubring _)
    (by rw [hS]; exact IsUniform.isBounded_powerBoundedSubring) hu D.ht
  have hb : (P.quotient J).ringOfDefinition = B := by
    rw [PairOfDefinition.quotient_ringOfDefinition]
    exact congrArg (Subring.map q) (PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition ..)
  have hbo : IsOpen (B : Set (R ⧸ J)) := hb ▸ (P.quotient J).isOpen_ringOfDefinition
  have hbb : IsBounded (B : Set (R ⧸ J)) := hb ▸ (P.quotient J).isBounded_ringOfDefinition
  let π : B := ⟨q (D.t ^ p), Subring.mem_map.mpr ⟨_, D.S.pow_mem D.ht p, rfl⟩⟩
  have hπ : IsPseudoUniformizer (π : R ⧸ J) :=
    (isPseudoUniformizer_iff.mpr ⟨hu.isUnit.pow p, hu.isTopologicallyNilpotent.pow hp.out.ne_zero⟩
      ).map (QuotientRing.isOpenQuotientMap_mk J).continuous
  have hdiv : π ^ p ∣ (p : B) := by
    obtain ⟨a, ha', he⟩ := D.div
    refine ⟨⟨q a, Subring.mem_map.mpr ⟨_, ha', rfl⟩⟩, Subtype.ext ?_⟩
    rw [Subring.coe_natCast, Subring.coe_mul, Subring.coe_pow]
    change (p : R ⧸ J) = q (D.t ^ p) ^ p * q a
    rw [← map_natCast q p, he, pow_mul, map_mul, map_pow]
  refine IsPerfectoidTateRing.of_bijective_frobeniusModPow hbo hbb hπ hdiv
    ⟨(TauCeti.frobeniusModPow_injective_iff hdiv).mpr ?_,
      (TauCeti.frobeniusModPow_surjective_iff hdiv).mpr ?_⟩
  · rintro y ⟨z, hz⟩
    obtain ⟨a, has, ha'⟩ := Subring.mem_map.mp y.property
    obtain ⟨b, hbs, hb'⟩ := Subring.mem_map.mp z.property
    have hm : a ^ p - D.t ^ (p * p) * b ∈ J := by
      apply Ideal.Quotient.eq.mp
      change q (a ^ p) = q (D.t ^ (p * p) * b)
      rw [map_pow, ha', pow_mul, map_mul, map_pow, hb']
      exact congrArg (fun u : B ↦ (u : R ⧸ J)) hz
    have hmem := D.S.sub_mem (D.S.pow_mem has p) (D.S.mul_mem (D.S.pow_mem D.ht (p * p)) hbs)
    obtain ⟨u, hus, huj, he⟩ := (hf.lifts hj) _ hmem hm
    have hpow : D.E (p * p) (a ^ p - u ^ p) := by
      exact RootLattice.E.trans ⟨b, hbs, (sub_sub_cancel ..)⟩ he
    obtain ⟨c, hcs, hc⟩ := RootLattice.close_roots has hus hpow
    refine ⟨⟨q c, Subring.mem_map.mpr ⟨_, hcs, rfl⟩⟩, Subtype.ext ?_⟩
    change (y : R ⧸ J) = q (D.t ^ p) * q c
    rw [← ha', ← map_mul, ← hc, map_sub]
    have hz' : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr huj
    rw [hz', sub_zero]
  · intro y
    obtain ⟨a, has, ha'⟩ := Subring.mem_map.mp y.property
    obtain ⟨u, hus, _, b, hbs, he⟩ := (hf.lifts (I := ⊤) le_top) _ has Submodule.mem_top
    refine ⟨⟨q u, Subring.mem_map.mpr ⟨_, hus, rfl⟩⟩,
      ⟨q b, Subring.mem_map.mpr ⟨_, hbs, rfl⟩⟩, Subtype.ext ?_⟩
    change (y : R ⧸ J) - q u ^ p = q (D.t ^ p) ^ p * q b
    rw [← ha', ← map_pow, ← map_sub, he, pow_mul, map_mul, map_pow]

end ScottishTwenty.Collision

namespace ScottishTwenty.Collision

variable {p : ℕ} {S : Type*} [CommRing S]

/-- A partition of unity for the two divisibility conditions on `p` and `f`.
Only the first power of the error exponent is needed. -/
theorem approximation_of_partition (hp : p ≠ 0)
    (hs : ∀ f : S, ∃ e : S, f ∣ e * p ∧ (p : S) ∣ (e - 1) * f) :
    AlgebraicApproximation p S := by
  refine ⟨1, fun x z ↦ ?_⟩
  let f := x ^ p + p * z
  obtain ⟨e, he, he'⟩ := hs f
  have h₁ : f ∣ e * x ^ p := by
    convert dvd_sub (dvd_mul_left f e) (dvd_mul_of_dvd_left he z) using 1
    unfold f
    ring
  have h₂ : (p : S) ∣ (e - 1) * x ^ p := by
    convert dvd_sub he' (dvd_mul_of_dvd_right (dvd_mul_right (p : S) z) (e - 1)) using 1
    unfold f
    ring
  refine ⟨e * x, ⟨p, ?_⟩, ?_⟩
  · rw [mul_pow]
    exact h₁.trans (mul_dvd_mul_right (dvd_pow_self _ hp) _)
  · rw [pow_one, show e * x - x = (e - 1) * x by ring, mul_pow]
    exact h₂.trans (mul_dvd_mul_right (dvd_pow_self _ hp) _)

/-- Principal two-generator ideals `(f,p)` suffice, including in rings with
zero divisors. The proof never cancels the common generator. -/
theorem approximation_of_principal_pairs (hp : p ≠ 0)
    (hs : ∀ f : S, (Ideal.span {f, (p : S)}).IsPrincipal) :
    AlgebraicApproximation p S := by
  apply approximation_of_partition hp
  intro f
  have := hs f
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span {f, (p : S)})
  change Ideal.span {f, (p : S)} = Ideal.span {d} at hd
  have hd' : d ∈ Ideal.span {f, (p : S)} := by
    rw [hd]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, v, he⟩ := Ideal.mem_span_pair.mp hd'
  have hf : f ∈ Ideal.span {f, (p : S)} := Ideal.subset_span (by simp)
  have hps : (p : S) ∈ Ideal.span {f, (p : S)} := Ideal.subset_span (by simp)
  rw [hd, Ideal.mem_span_singleton] at hf hps
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hps
  refine ⟨u * a, ⟨u * b, ?_⟩, ⟨-(v * a), ?_⟩⟩
  · rw [ha, hb]
    ring
  · have hu : u * a * f + (p : S) * (v * a) = f := by
      calc
        _ = (u * f + v * p) * a := by ring
        _ = f := by rw [he, ha]
    calc
      _ = u * a * f - f := by ring
      _ = (p : S) * -(v * a) := by
        rw [sub_eq_iff_eq_add]
        conv_rhs => rhs; rw [← hu]
        ring

theorem approximation_of_bezout (p : ℕ) [hp : Fact p.Prime] (S : Type*) [CommRing S]
    [IsBezout S] : AlgebraicApproximation p S :=
  approximation_of_principal_pairs hp.out.ne_zero fun f ↦
    IsBezout.isPrincipal_of_FG _ (Submodule.fg_span ((Set.finite_singleton _).insert f))

end ScottishTwenty.Collision

namespace ScottishTwenty.Collision

/-- An unconditional case of the quotient theorem in arbitrary characteristic. -/
theorem perfectoid_quotient_of_principal_pairs (p : ℕ) [hp : Fact p.Prime]
    {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R]
    (hs : ∀ f : powerBoundedSubring R, (Ideal.span {f, (p : powerBoundedSubring R)}).IsPrincipal)
    (I : Ideal R) :
    let J := I.radical.closure
    letI : IsClosed (J : Set R) := isClosed_closure
    letI : UniformSpace (R ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
    letI : IsUniformAddGroup (R ⧸ J) := isUniformAddGroup_of_addCommGroup
    letI : CompleteSpace (R ⧸ J) := QuotientAddGroup.completeSpace_right R J.toAddSubgroup
    IsPerfectoidTateRing p (R ⧸ J) :=
  perfectoid_closed_radical_quotient (approximation_of_principal_pairs hp.out.ne_zero hs) I

end ScottishTwenty.Collision
