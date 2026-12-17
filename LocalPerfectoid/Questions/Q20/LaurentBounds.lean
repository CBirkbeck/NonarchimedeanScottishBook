module
public import LocalPerfectoid.Questions.Q20.LaurentRing
import Mathlib.Tactic.Ring

/-! # Inverse Frobenius and the integral Laurent lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open Polynomial Filter Topology
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {S : Type} [CommRing S] [Algebra A S]
    (f g : ℕ → powerBoundedSubring A) [IsLocalization.Away (g 0 : A) S]
    (hu : IsUnit (f 0 : A)) (hf : ∀ n, f (n + 1) ^ p = f n) (hg : ∀ n, g (n + 1) ^ p = g n)
    (x : ℕ → S) (hx : ∀ n, algebraMap A S (g n : A) * x n = algebraMap A S (f n : A))
    (hx' : ∀ n, x (n + 1) ^ p = x n) (hxu : ∀ n, IsUnit (x n))
local notation "O" => powerBoundedSubring A
local notation "j" => RingHom.comp (algebraMap A S) (Subring.subtype (powerBoundedSubring A))
local notation "D" => polys j x
local notation "i" => incl j x

include hu hf hg hx hx' hxu in
theorem lower (w : O) (hw : IsPseudoUniformizer (w : A)) (hd : (w ^ 2) ^ p ∣ (p : O))
    (a : D) (ha : (i w ^ 2) ^ p ∣ a ^ p) : i w ∣ a := by
  obtain ⟨b, he⟩ := ha
  choose t ht using units j x hx' hxu
  have present (z : D) : ∀ᶠ n in atTop, ∃ (k : ℕ) (e : (O)[X]), eval₂ i (t n : D) e =
    (t n : D) ^ k * z := by
    have h : ∀ᶠ n in atTop, ∃ (k : ℕ) (e : (O)[X]), e.eval₂ j (x n) = x n ^ k * z.val := z.property
    filter_upwards [h] with n hn
    obtain ⟨k, e, he'⟩ := hn
    refine ⟨k, e, Subtype.ext ?_⟩
    rw [← Subring.subtype_apply, Polynomial.hom_eval₂, Subring.subtype_apply, ht,
      Subring.coe_mul, Subring.coe_pow, ht]
    exact he'
  obtain ⟨n, hrel, ⟨k, e, he'⟩, ⟨l, q, hq⟩⟩ :=
    ((clear_relation f g (Or.inl hu) hf hg x hx w hw).and ((present a).and (present b))).exists
  let E := X ^ l * e
  let Q := X ^ ((l + k) * p - l) * q
  have hE : E.eval₂ i (t n : D) = (t n : D) ^ (l + k) * a := by
    unfold E
    rw [eval₂_mul, eval₂_pow, eval₂_X, he', ← mul_assoc, ← pow_add]
  have hQ : Q.eval₂ i (t n : D) = (t n : D) ^ ((l + k) * p) * b := by
    have hle : l ≤ (l + k) * p := (Nat.le_add_right l k).trans
      (Nat.le_mul_of_pos_right _ hp.out.pos)
    unfold Q
    rw [eval₂_mul, eval₂_pow, eval₂_X, hq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  let Z := E ^ p - (C (w ^ 2)) ^ p * Q
  have hz : Z.eval₂ i (t n : D) = 0 := by
    simp only [Z, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, hE, hQ, map_pow, he, mul_pow, ← pow_mul]
    ring
  have hz' := congrArg (D).subtype hz
  rw [Polynomial.hom_eval₂, map_zero, Subring.subtype_apply, ht] at hz'
  obtain ⟨c, hc⟩ := hrel Z hz'
  have hbij : Function.Bijective (frobeniusModPow p hd) :=
    ⟨(frobeniusModPow_injective_iff hd).mpr fun a ↦
      (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := A) hp.out.ne_zero (hw.isUnit.pow 2)).mp,
     (frobeniusModPow_surjective_iff hd).mpr fun a ↦ by
      obtain ⟨b, hb⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
      exact ⟨b, hd.trans hb⟩⟩
  have hw' : IsUnit ((i w : D) : S) := hw.isUnit.map (algebraMap A S)
  have hr : IsRegular (i w) :=
    ⟨fun _ _ h ↦ Subtype.ext (hw'.mul_left_cancel (congrArg Subtype.val h)),
     fun _ _ h ↦ Subtype.ext (hw'.mul_right_cancel (congrArg Subtype.val h))⟩
  have ht' : (t (n + 1) : D) ^ p = (t n : D) :=
    Subtype.ext (by rw [Subring.coe_pow, ht, ht, hx'])
  have key := descend p i w hd hbij hr (f (n + 1)) (g (n + 1)) (t (n + 1))
    (Subtype.ext (by rw [Subring.coe_mul, ht]; exact hx _)) E Q c (by rw [hf, hg]; exact hc)
  rw [ht', hE] at key
  exact ((t n).isUnit.pow _).dvd_mul_left.mp key

end ScottishTwenty.Laurent
end
