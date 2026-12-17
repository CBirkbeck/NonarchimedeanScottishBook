module
public import LocalPerfectoid.Questions.Q20.FixedApproximation
public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Integral Kummer coordinates with controlled trace

For a p-th root of a unit, the successive translated and scaled generators
are integral. Their union has surjective Frobenius modulo p, and admits
trace weights with arbitrarily small loss. All computations are algebraic.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer

open Finset

variable {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)

/-- The scaling factor at level m. -/
def scale (t : ℕ → A) : ℕ → A
  | 0 => 1
  | m + 1 => scale t m * t (m + 1)

theorem scale_succ (t : ℕ → A) (m : ℕ) : scale t (m + 1) = scale t m * t (m + 1) := rfl

theorem scale_dvd (t : ℕ → A) (m : ℕ) (hm : 0 < m) : t 1 ∣ scale t m := by
  cases m with
  | zero => contradiction
  | succ m =>
    induction m with
    | zero => simp [scale]
    | succ m ih => exact dvd_mul_of_dvd_left (ih (Nat.succ_pos _)) _

variable {t : ℕ → A} (ht : ∀ m, t (m + 1) ^ p = t m)

include hp ht in
theorem scale_eq (m : ℕ) : scale t m ^ (p - 1) * t m = t 0 := by
  induction m with
  | zero => simp [scale]
  | succ m ih =>
    rw [scale_succ, mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos, ht, ih]

include hp in
theorem binomial (a b : A) :
    ∃ c : A, (a + b) ^ p = a ^ p + b ^ p + (p : A) * b * (a ^ (p - 1) + b * c) := by
  let F (i : ℕ) := b ^ i * a ^ (p - i) * (↑(p.choose i / p) : A)
  have h : (1 : ℕ) ∈ Ioo 0 p := mem_Ioo.mpr ⟨Nat.zero_lt_one, hp.one_lt⟩
  have he : b ^ 2 ∣ ∑ i ∈ (Ioo 0 p).erase 1, F i := by
    apply dvd_sum
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_erase.mp hi
    have := (mem_Ioo.mp hi').1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨c, hc⟩ := he
  refine ⟨c, ?_⟩
  rw [add_comm a, add_pow_prime_eq' hp, ← add_sum_erase _ F h, hc,
    show F 1 = b * a ^ (p - 1) by simp [F, Nat.div_self hp.pos]]
  ring

include hp in
/-- If u = a^p + L^p c, correct a in its class modulo L. -/
theorem correction {u a c b d L e v : A} (hu : u = a ^ p + L ^ p * c)
    (hc : c = b ^ p + (p : A) * d) (he : (p : A) = e * (L ^ (p - 1) * v ^ p)) :
    ∃ r : A, u = (a + L * b) ^ p + (L * v) ^ p * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a (L * b)
  have hh : (p : A) * L = (L * v) ^ p * e := by
    rw [he, mul_pow, show e * (L ^ (p - 1) * v ^ p) * L = L ^ (p - 1) * L * v ^ p * e by
      ring, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have hd : (p : A) = e * (L ^ (p - 1) * v ^ p) := he
  refine ⟨L ^ (p - 1) * e * d - e * a * b * r, ?_⟩
  rw [hu, hc, hr, mul_pow, show (p : A) * a * (L * b) * r = (p : A) * L * a * b * r by
    ring, hh, mul_pow, hd]
  ring

def Good (p : ℕ) (v x : A) : Prop := ∃ y : A, v ∣ x - y ^ p

variable {v x y : A}

include hp in
theorem Good.add (hv : v ∣ (p : A)) (hx : Good p v x) (hy : Good p v y) :
    Good p v (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
  refine ⟨a + b, ?_⟩
  rw [hr, show x + y - (a ^ p + b ^ p + (p : A) * a * b * r) = (x - a ^ p) + (y - b ^ p) - (p : A) *
    (a * b * r) by ring]
  exact dvd_sub (dvd_add ha hb) (dvd_mul_of_dvd_left hv _)

theorem Good.mul (hx : Good p v x) (hy : Good p v y) : Good p v (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a * b, ?_⟩
  rw [mul_pow, show x * y - a ^ p * b ^ p = (x - a ^ p) * y + a ^ p * (y - b ^ p) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

include hp in
/-- The next scaled coordinate produces a Frobenius preimage of this one.
The products t₁ ⋯ tₘ and tₘ are denoted by L and w. -/
theorem next_good {a b c d L w q e u s z z' : A}
    (hr : IsRegular (p : A)) (he : (p : A) = e * (L ^ (p - 1) * w))
    (hv : v ∣ L) (hq : q ^ p = w)
    (ha : u = a ^ p + L ^ p * c) (hx : (a + L * z) ^ p = u)
    (hc : c = b ^ p + (p : A) * d) (hz : z = b + q * z')
    (hs : e * u * s = 1) (hg : Good p v (-(s * a))) : Good p v z := by
  have hh : (p : A) * L = L ^ p * e * w := by
    have he' := congrArg (· * L) he
    rw [show e * (L ^ (p - 1) * w) * L = L ^ (p - 1) * L * e * w by ring, ← pow_succ,
      Nat.sub_add_cancel hp.pos] at he'
    exact he'
  rw [he] at hr
  have hw := hr.of_mul_right.of_mul_right
  have hL := hr.of_mul_right.of_mul_left
  have hLp : IsRegular (L ^ p) := by
    have hL' : IsRegular L := by
      rw [show p - 1 = p - 2 + 1 by have := hp.two_le; omega, pow_succ] at hL
      exact hL.of_mul_right
    exact hL'.pow _
  obtain ⟨r, h⟩ := binomial hp a (L * z)
  have eq : z ^ p + e * w * z * (a ^ (p - 1) + L * z * r) = c := by
    apply hLp.left
    change L ^ p * _ = L ^ p * _
    rw [ha] at hx
    rw [h, mul_pow, show (p : A) * (L * z) * (a ^ (p - 1) + L * z * r) =
      (p : A) * L * z * (a ^ (p - 1) + L * z * r) by ring, hh] at hx
    linear_combination hx
  obtain ⟨g, hg'⟩ := exists_add_pow_prime_eq hp b (q * z')
  have eq' : z' ^ p + e * z * (a ^ (p - 1) + L * z * r) = e * L ^ (p - 1) *
    (d - b * (q * z') * g) := by
    apply hw.left
    change w * _ = w * _
    rw [hz, hg', mul_pow, hq, he] at eq
    rw [hz]
    rw [hc, he] at eq
    linear_combination eq
  have hd : v ∣ z' ^ p + e * z * a ^ (p - 1) := by
    rw [show z' ^ p + e * z * a ^ (p - 1) = (z' ^ p + e * z * (a ^ (p - 1) + L * z * r)) - L *
      (e * z * z * r) by ring, eq']
    have hL' := hv.trans (dvd_pow_self L (show p - 1 ≠ 0 by have := hp.two_le; omega))
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hL' _) _) (dvd_mul_of_dvd_left hv _)
  obtain ⟨y, hy⟩ := hg
  refine ⟨y * z', ?_⟩
  have hpow : a ^ (p - 1) * a = a ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  have ha' : v ∣ z - -(s * a) * z' ^ p := by
    have hmul := dvd_mul_of_dvd_left hd (s * a)
    rw [show (z' ^ p + e * z * a ^ (p - 1)) * (s * a) = s * a * z' ^ p + e * z * s *
      (a ^ (p - 1) * a) by ring, hpow] at hmul
    have hrem : v ∣ L ^ p * (e * c * s * z) :=
      dvd_mul_of_dvd_left (hv.trans (dvd_pow_self L hp.ne_zero)) _
    rw [ha] at hs
    convert dvd_add hmul hrem using 1
    linear_combination -z * hs
  rw [mul_pow, show z - y ^ p * z' ^ p = (z - -(s * a) * z' ^ p) + (-(s * a) - y ^ p) * z' ^ p by
    ring]
  exact dvd_add ha' (dvd_mul_of_dvd_left hy _)

include hp in
/-- Modulo a single p-th power it is enough to solve modulo its root,
provided that the root in turn has a p-th root. -/
theorem good_lift {w : A} (hw : w ^ p = v) (hv : v ^ p ∣ (p : A))
    (h : ∀ x, Good p v x) (x : A) : Good p (v ^ p) x := by
  suffices ∀ n ≤ p, Good p (v ^ n) x from this p le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, hb⟩ := ih (by omega)
    obtain ⟨c, d, hd⟩ := h b
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a (w ^ n * c)
    refine ⟨a + w ^ n * c, ?_⟩
    rw [hr, mul_pow, ← pow_mul, mul_comm n p, pow_mul, hw,
      show x - (a ^ p + v ^ n * c ^ p + (p : A) * a * (w ^ n * c) * r) =
        x - a ^ p - v ^ n * c ^ p - (p : A) * (a * (w ^ n * c) * r) by
        ring, hb, ← mul_sub, hd, ← mul_assoc, ← pow_succ]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left ((pow_dvd_pow _ hn).trans hv) _)

/-- Input on the scalar lattice. Only one level of Frobenius and compatible
roots of a unit multiple of p are needed. -/
structure Data (p : ℕ) (S : Type*) [CommRing S] where
  t : ℕ → S
  e : Sˣ
  base : (p : S) = e.val * t 0
  roots : ∀ m : ℕ, t (m + 1) ^ p = t m
  surj : ∀ x : S, Good p (p : S) x

namespace Data
variable {S : Type*} [CommRing S] (D : Data p S)

include hp in
theorem relation (m : ℕ) : (p : S) = D.e.val * (scale D.t m ^ (p - 1) * D.t m) := by
  rw [scale_eq hp D.roots, D.base]

include hp in
theorem step {u a c : S} {m : ℕ} (ha : u = a ^ p + scale D.t m ^ p * c) :
    ∃ b d r : S, c = b ^ p + (p : S) * d ∧
      u = (a + scale D.t m * b) ^ p + scale D.t (m + 1) ^ p * r := by
  obtain ⟨b, d, hd⟩ := D.surj c
  have hc : c = b ^ p + (p : S) * d := sub_eq_iff_eq_add'.mp hd
  have he := D.relation hp m
  rw [← D.roots m] at he
  obtain ⟨r, hr⟩ := correction hp ha hc he
  exact ⟨b, d, r, hc, hr⟩

include hp in
theorem approx (u : S) (m : ℕ) : ∃ a c : S, u = a ^ p + scale D.t m ^ p * c := by
  induction m with
  | zero => exact ⟨0, u, by simp [scale, hp.ne_zero]⟩
  | succ m ih =>
    obtain ⟨a, c, ha⟩ := ih
    obtain ⟨b, d, r, _, hr⟩ := D.step hp ha
    exact ⟨_, r, hr⟩

theorem map_scale {B : Type*} [CommRing B] (φ : S →+* B) (m : ℕ) :
    φ (scale D.t m) = scale (φ ∘ D.t) m := by
  induction m with
  | zero => simp [scale]
  | succ m ih => rw [scale_succ, scale_succ, map_mul, ih, Function.comp_apply]

end Data

namespace Data
variable {S B : Type*} [CommRing S] [CommRing B]
  (D : Data p S) (φ : S →+* B) (u : Sˣ) (X : B)

def coordinates : Set B :=
  {z : B | ∃ (m : ℕ) (_ : 0 < m) (a c : S), u.val = a ^ p + scale D.t m ^ p * c ∧
    X = φ a + φ (scale D.t m) * z}

def lattice : Subring B :=
  Subring.closure (Set.range φ ∪ D.coordinates φ u X)

def baseMap : S →+* D.lattice φ u X :=
  φ.codRestrict _ (fun a ↦ Subring.subset_closure (Or.inl ⟨a, rfl⟩))

theorem baseMap_apply (a : S) : (D.baseMap φ u X a).val = φ a := rfl

theorem coordinate_mem {z : B} (h : z ∈ D.coordinates φ u X) : z ∈ D.lattice φ u X :=
  Subring.subset_closure (Or.inr h)

variable (hB : IsUnit (p : B))

include hp hB in
theorem unit_scale (m : ℕ) : IsUnit (φ (scale D.t m)) := by
  have h := congrArg φ (D.relation hp m)
  rw [map_natCast, map_mul, map_mul, map_pow] at h
  rw [h] at hB
  exact isUnit_of_dvd_unit (dvd_pow_self _ (show p - 1 ≠ 0 by have := hp.two_le; omega))
    (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hB))

include hp hB in
theorem coordinate_exists (m : ℕ) (hm : 0 < m) :
    ∃ (a : S) (z : B), z ∈ D.lattice φ u X ∧ X = φ a + φ (scale D.t m) * z := by
  obtain ⟨a, c, h⟩ := D.approx hp u.val m
  obtain ⟨z, hz⟩ := (D.unit_scale hp φ hB m).dvd (a := X - φ a)
  have he := sub_eq_iff_eq_add'.mp hz
  exact ⟨a, z, D.coordinate_mem φ u X ⟨m, hm, a, c, h, he⟩, he⟩

include hp hB in
theorem mem_root : X ∈ D.lattice φ u X := by
  obtain ⟨a, z, hz, h⟩ := D.coordinate_exists hp φ u X hB 1 Nat.zero_lt_one
  let T := D.lattice φ u X
  change X ∈ T
  rw [h]
  exact (show φ a + φ (scale D.t 1) * z ∈ T from
    T.add_mem (D.baseMap φ u X a).property (T.mul_mem (D.baseMap φ u X _).property hz))

include hB in
theorem regular : IsRegular (p : D.lattice φ u X) := by
  constructor <;> intro a b he <;> apply Subtype.ext
  · apply hB.mul_left_cancel
    simpa only [Subring.coe_mul, Subring.coe_natCast] using
      congrArg (fun z : D.lattice φ u X ↦ z.val) he
  · apply hB.mul_right_cancel
    simpa only [Subring.coe_mul, Subring.coe_natCast] using
      congrArg (fun z : D.lattice φ u X ↦ z.val) he

include hp in
theorem one_dvd : (D.baseMap φ u X (D.t 1)) ∣ (p : D.lattice φ u X) := by
  rw [← map_natCast (D.baseMap φ u X), D.base, ← D.roots 0, map_mul, map_pow]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ hp.ne_zero) _

include hp in
theorem good_base (s : S) :
    Good p (D.baseMap φ u X (D.t 1)) (D.baseMap φ u X s) := by
  obtain ⟨b, hb⟩ := D.surj s
  have h := map_dvd (D.baseMap φ u X) hb
  rw [map_natCast, map_sub, map_pow] at h
  exact ⟨_, (D.one_dvd hp φ u X).trans h⟩

variable (hX : X ^ p = φ u.val)

include hp hB hX in
theorem good_coordinate (z : D.lattice φ u X) (hz : z.val ∈ D.coordinates φ u X) :
    Good p (D.baseMap φ u X (D.t 1)) z := by
  obtain ⟨m, hm, a, c, ha, hz⟩ := hz
  obtain ⟨b, d, r, hc, hr⟩ := D.step hp ha
  obtain ⟨z', hz'⟩ := (D.unit_scale hp φ hB (m + 1)).dvd
    (a := X - φ (a + scale D.t m * b))
  have he := sub_eq_iff_eq_add'.mp hz'
  let w : D.lattice φ u X := ⟨z', D.coordinate_mem φ u X ⟨m + 1, Nat.succ_pos _, _, r, hr, he⟩⟩
  let ψ := D.baseMap φ u X
  let s : S := ((D.e * u)⁻¹).val
  have heq : ψ D.e.val * ψ u.val * ψ s = 1 := by
    rw [← map_mul, ← map_mul, show D.e.val * u.val * s = 1 from (D.e * u).mul_inv, map_one]
  have hgood : Good p (ψ (D.t 1)) (-(ψ s * ψ a)) := by
    rw [← map_mul, ← map_neg]
    exact D.good_base hp φ u X _
  have hs := congrArg ψ (D.relation hp m)
  rw [map_natCast, map_mul, map_mul, map_pow] at hs
  have hq : ψ (D.t (m + 1)) ^ p = ψ (D.t m) := by rw [← map_pow, D.roots]
  have ha' := congrArg ψ ha
  rw [map_add, map_pow, map_mul, map_pow] at ha'
  have hc' := congrArg ψ hc
  rw [map_add, map_pow, map_mul, map_natCast] at hc'
  refine next_good hp (z' := w) (D.regular φ u X hB) hs (map_dvd ψ (scale_dvd D.t m hm))
    hq ha' ?_ hc' ?_ heq hgood
  · apply Subtype.ext
    change (φ a + φ (scale D.t m) * z.val) ^ p = φ u.val
    rw [← hz, hX]
  apply Subtype.ext
  change z.val = φ b + φ (D.t (m + 1)) * z'
  rw [scale_succ, map_add, map_mul, map_mul] at he
  apply (D.unit_scale hp φ hB m).mul_left_cancel
  rw [mul_add, ← mul_assoc _ (φ (D.t _))]
  exact add_left_cancel ((hz.symm.trans he).trans (add_assoc ..))

include hp hB hX in
theorem good (x : D.lattice φ u X) :
    Good p (D.baseMap φ u X (D.t 1)) x := by
  let T := D.lattice φ u X
  let ψ := D.baseMap φ u X
  let P (z : B) (hz : z ∈ T) := Good p (ψ (D.t 1)) (⟨z, hz⟩ : T)
  refine Subring.closure_induction (p := P) ?_ ?_ ?_ ?_ ?_ ?_ x.property
  · rintro z (⟨s, rfl⟩ | hz)
    · exact D.good_base hp φ u X s
    exact D.good_coordinate hp φ u X hB hX _ hz
  · change Good p (ψ (D.t 1)) (0 : T)
    exact ⟨0, by simp [hp.ne_zero]⟩
  · change Good p (ψ (D.t 1)) (1 : T)
    exact ⟨1, by simp⟩
  · intro a b ha hb h g
    exact Good.add hp (D.one_dvd hp φ u X) h g
  · intro a ha h
    have hn : Good p (ψ (D.t 1)) (-1) := by
      simpa only [map_neg, map_one] using D.good_base hp φ u X (-1)
    have hw := hn.mul h
    rw [neg_one_mul] at hw
    exact hw
  · intro a b ha hb h g
    exact Good.mul h g

include hp hB hX in
theorem surjective (x : D.lattice φ u X) : Good p (p : D.lattice φ u X) x := by
  let ψ := D.baseMap φ u X
  have he : (p : D.lattice φ u X) = ψ D.e.val * (ψ (D.t 1)) ^ p := by
    rw [← map_pow, D.roots, ← map_mul, ← D.base, map_natCast]
  obtain ⟨y, hy⟩ := good_lift hp (v := ψ (D.t 1)) (w := ψ (D.t 2))
    (by rw [← map_pow, D.roots]) (by rw [he]; exact dvd_mul_left _ _)
    (D.good hp φ u X hB hX) x
  refine ⟨y, ?_⟩
  rw [he]
  exact (mul_dvd_mul ((D.e.isUnit.map ψ).dvd (a := (1 : D.lattice φ u X))) hy).trans
    (by rw [one_mul])

/-- The construction iterates over the Kummer lattice itself. -/
def next (hp : p.Prime) (hB : IsUnit (p : B)) (hX : X ^ p = φ u.val) :
    Data p (D.lattice φ u X) where
  t m := D.baseMap φ u X (D.t m)
  e := Units.map (D.baseMap φ u X) D.e
  base := by
    change _ = D.baseMap φ u X D.e.val * D.baseMap φ u X _
    rw [← map_mul, ← D.base, map_natCast]
  roots m := by rw [← map_pow, D.roots]
  surj := D.surjective hp φ u X hB hX

open Polynomial in
theorem scaled_integral (φ : S →+* B) {z : B} {a c L r : S}
    (hL : IsUnit (φ L)) (hr : (p : S) = L ^ (p - 1) * r)
    (hc : (φ a + φ L * z) ^ p = φ (a ^ p + L ^ p * c)) (hp : p.Prime) : φ.IsIntegralElem z := by
  let g (i : ℕ) := r * L ^ (i - 1) * a ^ (p - i) * (↑(p.choose i / p) : S)
  let F (i : ℕ) : S[X] := C (g i) * Polynomial.X ^ i
  have hdeg : (∑ i ∈ Ioo 0 p, F i).natDegree ≤ p - 1 :=
    natDegree_sum_le_of_forall_le _ _ (fun i hi ↦ (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le i).trans (by have := (mem_Ioo.mp hi).2; omega)))
  refine ⟨Polynomial.X ^ p - (C c - ∑ i ∈ Ioo 0 p, F i), monic_X_pow_sub
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)), ?_⟩
  · exact (natDegree_sub_le ..).trans_lt (max_lt (by simp [hp.pos])
      (hdeg.trans_lt (Nat.sub_lt hp.pos Nat.zero_lt_one)))
  change eval₂RingHom φ z (_ : S[X]) = 0
  have hX : eval₂RingHom φ z Polynomial.X = z := eval₂_X _ _
  have hC (c : S) : eval₂RingHom φ z (C c) = φ c := eval₂_C _ _
  rw [map_sub, map_pow, map_sub, map_sum, hX, hC, sub_eq_zero]
  apply (hL.pow p).mul_left_cancel
  rw [mul_sub, Finset.mul_sum]
  have hmul (i : ℕ) (hi : i ∈ Ioo 0 p) :
      φ L ^ p * (eval₂RingHom φ z) (F i) =
      (p : B) * ((φ L * z) ^ i * φ a ^ (p - i) * (↑(p.choose i / p) : B)) := by
    have hpow : φ L ^ p * φ L ^ (i - 1) = φ L ^ (p - 1) * φ L ^ i := by
      rw [← pow_add, ← pow_add, show p + (i - 1) = p - 1 + i by
        have := (mem_Ioo.mp hi).1; have := hp.pos; omega]
    have he : (p : B) = φ L ^ (p - 1) * φ r := by
      rw [← map_pow, ← map_mul, ← hr, map_natCast]
    rw [he, mul_pow]
    simp only [F, g, map_mul, map_natCast, map_pow, hX, hC]
    linear_combination φ r * z ^ i * φ a ^ (p - i) * (↑(p.choose i / p) : B) * hpow
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
  rw [add_comm, add_pow_prime_eq' hp, mul_pow, map_add, map_mul, map_pow, map_pow] at hc
  linear_combination hc

include hp hB hX in
theorem integral : (D.baseMap φ u X).IsIntegral := by
  intro z
  apply RingHom.IsIntegralElem.of_map (g := (D.lattice φ u X).subtype) Subtype.val_injective
  change φ.IsIntegralElem z.val
  refine Subring.closure_induction (p := fun a _ ↦ φ.IsIntegralElem a)
    ?_ φ.isIntegralElem_zero φ.isIntegralElem_one (fun _ _ _ _ ↦ RingHom.IsIntegralElem.add φ)
    (fun _ _ ↦ RingHom.IsIntegralElem.neg φ) (fun _ _ _ _ ↦ RingHom.IsIntegralElem.mul φ) z.property
  rintro a (⟨s, rfl⟩ | ⟨m, hm, b, c, ha, h⟩)
  · exact φ.isIntegralElem_map
  refine scaled_integral φ (a := b) (c := c) (r := D.e.val * D.t m)
    (D.unit_scale hp φ hB m) ?_ ?_ hp
  · rw [D.relation hp m, mul_left_comm]
  · rw [← h, hX, ha]

include hp in
theorem inverse_mem (hB : IsUnit (p : B)) (hX : X ^ p = φ u.val) :
    ∃ Y ∈ D.lattice φ u X, X * Y = 1 := by
  refine ⟨X ^ (p - 1) * φ (u⁻¹).val, (D.lattice φ u X).mul_mem
    ((D.lattice φ u X).pow_mem (D.mem_root hp φ u X hB) _) (D.baseMap φ u X _).property, ?_⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos, hX, ← map_mul, u.mul_inv, map_one]

include hp in
private theorem moments (hX : X ^ p = φ u.val)
    (σ : ℕ → B →+* B) (hσ : ∀ j a, σ j (φ a) = φ a)
    (hζ : ∀ r : ℕ, 0 < r → r < p → ∑ j ∈ range p, (σ j X) ^ r = 0)
    (Y : B) (hY : X * Y = 1) (b : S) :
    ∑ j ∈ range p, (φ b * σ j Y + 1) ^ (p - 1) = (p : B) := by
  simp only [add_pow, one_pow, mul_one, mul_pow]
  rw [sum_comm, sum_eq_single 0]
  · simp
  · intro r hr hr0
    have hrp : r < p := by
      rw [mem_range, Nat.sub_add_cancel hp.pos] at hr
      exact hr
    have hm (j : ℕ) : (σ j Y) ^ r = (σ j X) ^ (p - r) * φ (u⁻¹).val := by
      have he : (σ j X) ^ p * φ (u⁻¹).val = 1 := by
        rw [← map_pow, hX, hσ, ← map_mul, u.mul_inv, map_one]
      calc
        _ = ((σ j X) ^ p * φ (u⁻¹).val) * (σ j Y) ^ r := by rw [he, one_mul]
        _ = _ := by
          conv_lhs => lhs; lhs; rhs; rw [← Nat.sub_add_cancel hrp.le]
          rw [pow_add, mul_right_comm _ (φ _), mul_assoc _ ((σ j X) ^ r), ← mul_pow, ← map_mul, hY,
            map_one, one_pow, mul_one]
    simp_rw [hm]
    rw [← sum_mul, ← mul_sum, ← sum_mul, hζ _ (by omega) (by omega), zero_mul, mul_zero, zero_mul]
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.succ_pos _)))

include hp hB hX in
/-- After multiplication by tₘ a trace-one weight is integral. The whole
tower may therefore use a summable sequence of trace losses. -/
theorem trace_weight (σ : ℕ → B →+* B) (hσ : ∀ j a, σ j (φ a) = φ a)
    (hζ : ∀ r : ℕ, 0 < r → r < p → ∑ j ∈ range p, (σ j X) ^ r = 0)
    (m : ℕ) (hm : 0 < m) :
    ∃ v ∈ D.lattice φ u X, (∑ j ∈ range p, σ j v) = φ (D.t m) := by
  obtain ⟨a, z, hz, ha⟩ := D.coordinate_exists hp φ u X hB m hm
  obtain ⟨Y, hY, hXY⟩ := D.inverse_mem hp φ u X hB hX
  let T := D.lattice φ u X
  let e := D.e
  let V := (z * Y) ^ (p - 1) * φ (e⁻¹).val
  have hv : V ∈ T := T.mul_mem (T.pow_mem (T.mul_mem hz hY) _) (D.baseMap φ u X _).property
  refine ⟨V, hv, ?_⟩
  have he : φ (scale D.t m) * (z * Y) = φ (-a) * Y + 1 := by
    rw [map_neg, neg_mul, ← mul_assoc, ← sub_eq_iff_eq_add'.mpr ha, sub_mul, hXY]
    ring
  have hs (j : ℕ) :
      φ (scale D.t m) ^ (p - 1) * σ j V =
        (φ (-a) * σ j Y + 1) ^ (p - 1) * φ (e⁻¹).val := by
    have h := congrArg (σ j) he
    rw [map_mul, hσ, map_add, map_mul (σ j) (φ (-a)) Y, hσ, map_one] at h
    unfold V
    rw [map_mul, hσ, map_pow, ← mul_assoc, ← mul_pow, h]
  apply ((D.unit_scale hp φ hB m).pow (p - 1)).mul_left_cancel
  rw [mul_sum]
  simp_rw [hs]
  rw [← sum_mul, moments hp φ u X hX σ hσ hζ Y hXY (-a), ← map_natCast φ,
    ← map_mul, ← map_pow, ← map_mul]
  apply congrArg φ
  rw [D.relation hp m, mul_right_comm, D.e.mul_inv, one_mul]

theorem power_sums (σ : ℕ → B →+* B) (ζ : B)
    (hσ : ∀ j, σ j X = ζ ^ j * X) (hζ : ζ ^ p = 1)
    (hunit : ∀ r : ℕ, 0 < r → r < p → IsUnit (ζ ^ r - 1))
    (r : ℕ) (hr : 0 < r) (hrp : r < p) :
    ∑ j ∈ range p, (σ j X) ^ r = 0 := by
  have h : ∑ j ∈ range p, (ζ ^ r) ^ j = 0 := by
    apply (hunit r hr hrp).mul_right_cancel
    rw [geom_sum_mul, ← pow_mul, mul_comm r p, pow_mul, hζ, one_pow, sub_self, zero_mul]
  simp_rw [hσ, mul_pow, ← pow_mul, mul_comm _ r, pow_mul]
  rw [← sum_mul, h, zero_mul]

end Data

open TauCeti TauCeti.Perfectoid TauCeti.Huber
variable (p : ℕ) [Fact p.Prime]

/-- No Kummer-specific assumption is needed on the original perfectoid lattice. -/
theorem data_of_integral (S : Type*) [CommRing S] [IsIntegralPerfectoid p S] :
    Nonempty (Data p S) := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact ⟨⟨fun _ ↦ 1, 1, Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _,
      IsIntegralPerfectoid.exists_natCast_dvd_sub_pow⟩⟩
  have : Fact ¬IsUnit (p : S) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  obtain ⟨t, e, he⟩ := IsIntegralPerfectoid.exists_associated_untilt_natCast (p := p) (A := S)
  refine ⟨⟨fun m ↦ (((frobeniusEquiv (PreTilt S p) p).symm^[m]) t).untilt, e, ?_, ?_,
    IsIntegralPerfectoid.exists_natCast_dvd_sub_pow⟩⟩
  · exact he.symm.trans (mul_comm _ _)
  intro m
  rw [Function.iterate_succ_apply', ← map_pow, frobeniusEquiv_symm_pow_p]

theorem data_of_perfectoid (R : Type*) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] :
    Nonempty (Data p (powerBoundedSubring R)) :=
  data_of_integral p _

end ScottishTwenty.Kummer
end
