module
public import LocalPerfectoid.Questions.Q20.TwentyPolynomial
import Mathlib.Tactic.Ring

/-!
# Testing split extensions on the integral images in reduced principal quotients

A criterion on the image of A° in each A/√(f) suffices. Unlike the
principal-pair argument, no choice of gcd or partition is used. The
denominator-clearing argument does not require multiplication by f to
be injective, or the principal ideal to be closed.
-/

@[expose] public section
namespace ScottishTwenty.Split
open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision Filter Topology

variable {A : Type} [CommRing A] {p : ℕ}

/-- Clear a denominator in the radical by increasing the exponent, using
the equation h^p = f + pz. The product f c is known to be integral. -/
theorem clear_radical (S : Subring A) (f h z : S) (e : h ^ p = f + p * z)
    (d : ℕ) (c : A) (hc : (h : A) ^ d = (f : A) * c)
    (n : ℕ) (hn : (p : A) ^ n * c ∈ S) : ∃ m : ℕ, f ∣ h ^ m := by
  induction n generalizing d c with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact ⟨d, ⟨c, hn⟩, Subtype.ext (by rw [Subring.coe_pow]; exact hc)⟩
  | succ n ih =>
    refine ih (d + p) (c * (h : A) ^ p) ?_ ?_
    · rw [pow_add, hc, mul_assoc]
    have eh : (h : A) ^ p = (f : A) + (p : A) * (z : A) := by
      simpa only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast] using
        congrArg (fun t : S ↦ (t : A)) e
    have e' : (p : A) ^ n * (c * (h : A) ^ p) =
        (p : A) ^ n * (h : A) ^ d + (p : A) ^ (n + 1) * c * z := by
      rw [eh, hc, pow_succ]
      ring
    rw [e']
    exact S.add_mem
      (S.mul_mem (S.pow_mem (by simpa only [Subring.coe_natCast] using (p : S).property) _)
      (S.pow_mem h.property _))
      (S.mul_mem hn z.property)

variable [hp : Fact p.Prime] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A]

/-- A p-th root of any element of the integral image in the reduced
principal quotient is again in that image. -/
def PrincipalImageRootClosed (p : ℕ) (A : Type) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] : Prop :=
  ∀ f : powerBoundedSubring A,
    let I := (Ideal.span {(f : A)}).radical
    let T := (powerBoundedSubring A).map (Ideal.Quotient.mk I)
    ∀ a : A ⧸ I, a ^ p ∈ T → a ∈ T

theorem approximation_of_principal_images
    (v : powerBoundedSubring A) (hv : IsUnit (v : A))
    (hd : v ^ p ∣ (p : powerBoundedSubring A))
    (he : (p : powerBoundedSubring A) ∣ v ^ p)
    (hr : PrincipalImageRootClosed p A) :
    AlgebraicApproximation p (powerBoundedSubring A) := by
  let S := powerBoundedSubring A
  refine ⟨1, fun x z ↦ ?_⟩
  let f := x ^ p + p * z
  let I := (Ideal.span {(f : A)}).radical
  let q := Ideal.Quotient.mk I
  obtain ⟨u, hu⟩ := hd
  obtain ⟨a, ha⟩ := hv.dvd (a := (x : A))
  have hx : q a ^ p ∈ S.map q := by
    apply Subring.mem_map.mpr
    refine ⟨_, S.neg_mem (S.mul_mem u.property z.property), ?_⟩
    have hf : q (f : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.le_radical (Ideal.mem_span_singleton_self _))
    have hg : (p : A) = (v : A) ^ p * u := by
      simpa only [Subring.coe_natCast, Subring.coe_mul, Subring.coe_pow] using
        congrArg (fun t : S ↦ (t : A)) hu
    unfold f at hf
    rw [Subring.coe_add, Subring.coe_pow, Subring.coe_mul, Subring.coe_natCast, ha, hg,
      mul_pow, mul_assoc, ← mul_add, map_mul] at hf
    have hq := ((hv.pow p).map q).mul_right_eq_zero.mp hf
    rw [map_add, map_pow] at hq
    rw [map_neg, neg_eq_iff_add_eq_zero]
    rwa [add_comm]
  obtain ⟨b, hb, hb'⟩ := Subring.mem_map.mp (hr f (q a) hx)
  let y : S := ⟨b, hb⟩
  let t := x - v * y
  have ht : (t : A) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q ((x : A) - (v : A) * b) = 0
    rw [ha, map_sub, map_mul, map_mul, hb', sub_self]
  obtain ⟨d, hd'⟩ := ht
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hd'
  have hdiff : (p : S) ∣ (t - x) ^ p := by
    rw [show t - x = v * (-y) by unfold t; ring, mul_pow]
    exact he.trans (dvd_mul_right _ _)
  obtain ⟨r, hrr⟩ := exists_add_pow_prime_eq hp.out (t - x) x
  rw [sub_add_cancel] at hrr
  obtain ⟨w, hw⟩ := hdiff
  have ht' : t ^ p = f + (p : S) * (w + (t - x) * x * r - z) := by
    rw [hrr, hw]
    unfold f
    ring
  have hp0 := IsPerfectoidTateRing.isTopologicallyNilpotent_natCast (R := A) (p := p)
  have htend : Tendsto (fun n : ℕ ↦ (p : A) ^ n * c) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp0.mul (tendsto_const_nhds (x := c))
  obtain ⟨n, hn⟩ := (htend.eventually ((isOpen_powerBoundedSubring A).mem_nhds S.zero_mem)).exists
  exact ⟨t, clear_radical S f t _ ht' d c hc n hn, by rw [pow_one]; exact ⟨w, hw⟩⟩

theorem perfectoid_split_of_principal_images
    (v : powerBoundedSubring A) (hv : IsUnit (v : A))
    (hd : v ^ p ∣ (p : powerBoundedSubring A))
    (he : (p : powerBoundedSubring A) ∣ v ^ p)
    (hr : PrincipalImageRootClosed p A)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (hs : SwanSeminormal B)
    (split : ∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → powerBoundedSubring A),
      (∏ i, (b.val - algebraMap A B (x i : A))) = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  perfectoid_of_split_equations (approximation_of_principal_images v hv hd he hr) hs split w hw

end ScottishTwenty.Split
