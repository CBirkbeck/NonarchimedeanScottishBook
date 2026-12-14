module

public import LocalPerfectoid.Questions.Q18.EighteenNewton
public import LocalPerfectoid.Questions.Q18.EighteenTrace

/-!
# Integral trace witnesses at a fixed ramification threshold

For z satisfying zᵖ = π²ᵖ z + a, a trace witness x yields the approximate
root Tr(xz)/π. Conversely two approximate roots b, c of a, b give an
integral element (z - b - π²c)^(p-1) / π^(2p-1). Its trace is π times a
unit. The proof does not invoke almost purity.
-/

@[expose] public section
namespace ScottishEighteen
noncomputable section

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
variable (p : ℕ) [hp : Fact p.Prime] (R : Subring A)

def HasTrace (π a : A) : Prop :=
  ∃ x : testRing p π a, IsIntegral R x ∧ Algebra.trace A _ x = π

theorem test_integral {π a : A} (hπ : π ∈ R) (ha : a ∈ R) :
    IsIntegral R (AdjoinRoot.root (testPoly p π a)) := by
  refine ⟨testPoly p (⟨π,hπ⟩ : R) ⟨a,ha⟩,test_monic hp.out.one_lt _ _,?_⟩
  unfold testPoly
  rw [ Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_add,
    Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_C,
    sub_eq_zero]
  exact test_relation p π a

theorem trace_to_root [IsReduced A] (hpA : IsUnit (p : A) ∨ (p : A) = 0)
    (hR : ∀ x : A, IsIntegral R x → x ∈ R)
    {π a e : A} (hπ : π ∈ R) (hu : IsUnit π) (he : e ∈ R)
    (hpπ : (p:A) = π^(2*p+2)*e) (ha : a ∈ R) (ht : HasTrace p R π a) :
    ∃ b ∈ R, ∃ c ∈ R, a - b^p = π^p * c := by
  obtain ⟨x,hx,htr⟩ := ht
  let D := testRing p π a
  let z : D := AdjoinRoot.root (testPoly p π a)
  let T := Algebra.trace A D
  have hz := test_integral p R hπ ha
  obtain ⟨u,hru,hu'⟩ := trace_frob p hpA R hR x hx
  obtain ⟨v,hrv,hv⟩ := trace_frob p hpA R hR (x*z) (hx.mul hz)
  have hw := trace_integral R hR (x^p * z) ((hx.pow p).mul hz)
  let c := π^2*e*(a*u-v) - T (x^p*z)
  have hc : c ∈ R := R.sub_mem
    (R.mul_mem (R.mul_mem (R.pow_mem hπ 2) he) (R.sub_mem (R.mul_mem ha hru) hrv)) hw
  obtain ⟨b,hb⟩ := (hu.dvd : π ∣ T (x*z))
  have heq : a - b^p = π^p*c := by
    apply (hu.pow p).mul_left_cancel
    have ht : T (x^p) = π^p - (p:A)*u := by
      rw [htr] at hu'
      rw [← hu', sub_sub_cancel]
    change T (x*z)^p - T ((x*z)^p) = _ at hv
    have hz' : z^p = algebraMap A D (π^(2*p))*z + algebraMap A D a := test_relation p π a
    rw [hb,mul_pow,mul_pow,hz',mul_add,mul_left_comm (x^p),mul_comm (x^p) (algebraMap A D a),
      map_add,← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,ht,hpπ,pow_add,two_mul,pow_add] at hv
    unfold c
    linear_combination -hv
  have hbr : b ∈ R := hR _ (IsIntegral.of_pow hp.out.pos (by
    have he' : b^p = a - π^p*c := by rw [← heq,sub_sub_cancel]
    rw [he']
    exact isIntegral_algebraMap (R := R) (x := (⟨_,R.sub_mem ha
      (R.mul_mem (R.pow_mem hπ p) hc)⟩ : R))))
  exact ⟨b,hbr,c,hc,heq⟩

theorem pow_error {x y : A} (hx : x ∈ R) (hy : y ∈ R) :
    ∃ t ∈ R, (x-y)^p = x^p-y^p + p*t := by
  let I := Ideal.span {(p:R)}
  let f := Ideal.Quotient.mk I
  have he : f (((⟨x,hx⟩ : R) - ⟨y,hy⟩)^p) = f ((⟨x,hx⟩ : R)^p - (⟨y,hy⟩ : R)^p) := by
    rcases subsingleton_or_nontrivial (R ⧸ I) with h|h
    · exact Subsingleton.elim _ _
    have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    rw [map_pow,map_sub,map_sub,map_pow,map_pow,sub_pow_char]
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  exact ⟨t,t.property,sub_eq_iff_eq_add'.mp (congrArg Subtype.val ht)⟩

private theorem main_integrality [Algebra R C] [IsScalarTower R A C]
    {π e a b c d₁ d₂ : A} (hπ : π ∈ R) (hu : IsUnit π)
    (he : e ∈ R) (hpπ : (p:A) = π^(2*p+2)*e)
    (hb : b ∈ R) (hc : c ∈ R) (hd₁ : d₁ ∈ R) (hd₂ : d₂ ∈ R)
    (hb' : a - b^p = π^(2*p+2) * d₁) (hc' : b - c^p = π^(2*p+2) * d₂)
    {z : C} (hz : IsIntegral R z)
    (hz' : z^p = algebraMap A C (π^(2*p))*z + algebraMap A C a) :
    ∃ x : C, IsIntegral R x ∧
      algebraMap A C (π^(2*p))*x =
        algebraMap A C π * (z - algebraMap A C (b+π^2*c))^(p-1) := by
  let f := algebraMap A C
  let I := (integralClosure R C).toSubring
  have hf {u : A} (h : u ∈ R) : f u ∈ I := by
    change IsIntegral R (algebraMap A C u)
    exact (show IsIntegral R u from isIntegral_algebraMap (x := (⟨u,h⟩ : R))).algebraMap
  have hw : IsUnit (f π) := hu.map f
  have hwp : (p:C) = (f π)^(2*p+2)*f e := by
    rw [← map_natCast f,hpπ,map_mul,map_pow]
  have map_err {u v d : A} (h : u-v^p = π^(2*p+2)*d) :
      f u - (f v)^p = (f π)^(2*p+2)*f d := by
    rw [← map_pow, ← map_sub,h,map_mul,map_pow]
  obtain ⟨t,ht,het⟩ := pow_error p I (show z ∈ I from hz) (hf hb)
  obtain ⟨r,hr⟩ := ((hw.pow 2).dvd : (f π)^2 ∣ z - f b)
  let q := f d₁ + f e * t
  have hq : q ∈ I := I.add_mem (hf hd₁) (I.mul_mem (hf he) ht)
  have hrp : r^p = z + (f π)^2*q := by
    apply (hw.pow (2*p)).mul_left_cancel
    change z^p = (f _) * z + f _ at hz'
    rw [hr, mul_pow, ← pow_mul, hz',add_sub_assoc,map_err hb',hwp,pow_add] at het
    unfold q
    rw [het,map_pow]
    ring
  have hri : r ∈ I := IsIntegral.of_pow hp.out.pos (by
    rw [hrp]
    exact I.add_mem hz (I.mul_mem (I.pow_mem (hf hπ) 2) hq))
  obtain ⟨t',ht',het'⟩ := pow_error p I hri (hf hc)
  let s := r - f c
  let q' := r + q + (f π)^(2*p)*(f d₂ + f e*t')
  have hq' : q' ∈ I := I.add_mem (I.add_mem hri hq) (I.mul_mem (I.pow_mem (hf hπ) _)
    (I.add_mem (hf hd₂) (I.mul_mem (hf he) ht')))
  have hsp : s^p = (f π)^2*q' := by
    have heq : z = f b + (f π)^2*r := sub_eq_iff_eq_add'.mp hr
    unfold s q'
    rw [het',hrp,heq,hwp,pow_add]
    linear_combination map_err hc'
  obtain ⟨x,hx⟩ := (hw.dvd : f π ∣ s^(p-1))
  refine ⟨x,IsIntegral.of_pow hp.out.pos ?_,?_⟩
  · have hex : x^p = (f π)^(p-2) * q'^(p-1) := by
      apply (hw.pow p).mul_left_cancel
      rw [← mul_pow, ← hx, ← pow_mul, Nat.mul_comm, pow_mul,hsp,mul_pow,← pow_mul,← mul_assoc,
        ← pow_add,show 2*(p-1) = p+(p-2) by have := hp.out.two_le;omega]
    rw [hex]
    exact I.mul_mem (I.pow_mem (hf hπ) _) (I.pow_mem hq' _)
  · have heq : z - f (b+π^2*c) = (f π)^2*s := by
      unfold s
      rw [map_add,map_mul,map_pow,← sub_sub,hr,mul_sub]
    change f _ * x = f _ * (z - f _)^_
    rw [heq,mul_pow,hx,← pow_mul,map_pow,show 2*p = 2*(p-1)+2 by have := hp.out.one_le;omega,
      pow_add]
    ring

/-- Two successive approximate roots yield an integral trace witness. -/
theorem trace_of_two_roots {π e a b c d₁ d₂ : A} (hπ : π ∈ R) (hu : IsUnit π)
    (he : e ∈ R) (hpπ : (p:A) = π^(2*p+2)*e)
    (hrad : ∀ r ∈ R, ∃ v ∈ R, (π*r + 1)*v = 1)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd₁ : d₁ ∈ R) (hd₂ : d₂ ∈ R)
    (hb' : a - b^p = π^(2*p+2) * d₁) (hc' : b - c^p = π^(2*p+2) * d₂) :
    HasTrace p R π a := by
  let C := testRing p π a
  let f := algebraMap A C
  obtain ⟨x,hx,hx'⟩ := main_integrality p R hπ hu he hpπ hb hc hd₁ hd₂ hb' hc'
    (test_integral p R hπ ha) (test_relation p π a)
  let y := b+π^2*c
  let r := -(π^(2*p+1)*e + π*e*(-y)^(p-1))
  have hr : r ∈ R := R.neg_mem (R.add_mem (R.mul_mem (R.pow_mem hπ _) he)
    (R.mul_mem (R.mul_mem hπ he)
      (R.pow_mem (R.neg_mem (R.add_mem hb (R.mul_mem (R.pow_mem hπ _) hc))) _)))
  have htr : Algebra.trace A C x = -π * (π*r+1) := by
    apply (hu.pow (2*p)).mul_left_cancel
    have h := congrArg (Algebra.trace A C) hx'
    rw [← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    change π^(2*p) * Algebra.trace A C x =
      π * Algebra.trace A (testRing p π a) ((AdjoinRoot.root (testPoly p π a) -
        algebraMap A _ y)^(p-1)) at h
    rw [h,trace_shift hp.out.one_lt,hpπ,pow_add]
    unfold r
    rw [pow_add]
    ring
  obtain ⟨v,hv,hve⟩ := hrad r hr
  have hiv : IsIntegral R (f v) :=
    (show IsIntegral R v from isIntegral_algebraMap (x := (⟨v,hv⟩ : R))).algebraMap
  refine ⟨f v * (-x),hiv.mul hx.neg,?_⟩
  change Algebra.trace A C (algebraMap A C v * (-x)) = π
  rw [← Algebra.smul_def,map_smul,map_neg,smul_eq_mul,htr,neg_mul,neg_neg,mul_comm,
    mul_assoc,hve,mul_one]

end
end ScottishEighteen
