module
public import LocalPerfectoid.Shared.GaussRelation
public import LocalPerfectoid.Shared.AlmostStep

/-! # Inverse Frobenius on a tower of polynomial presentations -/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial
variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}

theorem at_zero (a : ℕ → R) (ha : ∀ n, a (n+1)^p = a n) (n : ℕ) :
    a n ^ (p^n) = a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_mul,ha,ih]

theorem later (i : R →+* S) (x : ℕ → S) (hx : ∀ n, x (n+1)^p = x n)
    (a : S) (ha : ∃ (n : ℕ) (e : R[X]), e.eval₂ i (x n) = a) :
    ∀ᶠ n in Filter.atTop, ∃ e : R[X], e.eval₂ i (x n) = a := by
  obtain ⟨n,e,he⟩ := ha
  refine Filter.eventually_atTop.2 ⟨n,fun m hm ↦ ?_⟩
  induction m,hm using Nat.le_induction with
  | base => exact ⟨e,he⟩
  | succ m _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q.comp (X^p),by rw [eval₂_comp,eval₂_pow,eval₂_X,hx,hq]⟩

theorem union_subring (i : R →+* S) (x : ℕ → S) (hx : ∀ n, x (n+1)^p = x n) :
    ∃ D : Subring S, ∀ z : S, z ∈ D ↔ ∃ (n : ℕ) (e : R[X]), e.eval₂ i (x n) = z := by
  let D : Subring S :=
    { carrier := {z | ∃ (n : ℕ) (e : R[X]), e.eval₂ i (x n) = z}
      one_mem' := ⟨0,1,eval₂_one _ _⟩
      zero_mem' := ⟨0,0,eval₂_zero _ _⟩
      neg_mem' := by
        rintro _ ⟨n,e,rfl⟩
        exact ⟨n,-e,eval₂_neg _⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨n,⟨e,he⟩,⟨q,hq⟩⟩ :=
          ((later i x hx a ha).and (later i x hx b hb)).exists
        exact ⟨n,e+q,by rw [eval₂_add,he,hq]⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨n,⟨e,he⟩,⟨q,hq⟩⟩ :=
          ((later i x hx a ha).and (later i x hx b hb)).exists
        exact ⟨n,e*q,by rw [eval₂_mul,he,hq]⟩ }
  exact ⟨D, fun _ ↦ Iff.rfl⟩

theorem eval_surj_mod (p : ℕ) [hp : Fact p.Prime] (i : R →+* S)
    (hR : ∀ a : R, ∃ b, (p:R) ∣ a - b^p) (x y : S) (hy : y^p = x)
    (e : R[X]) : ∃ b : S, (p:S) ∣ e.eval₂ i x - b^p := by
  induction e using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    obtain ⟨z,hz⟩ := (Commute.all u v).exists_add_pow_prime_eq hp.out
    use u+v
    rw [eval₂_add,hz]
    convert dvd_sub (dvd_add hu hv) (dvd_mul_right (p:S) (u*v*z)) using 1
    ring
  | monomial n a =>
    obtain ⟨b,hb⟩ := hR a
    have h := map_dvd i hb
    rw [map_sub,map_pow,map_natCast] at h
    refine ⟨i b * y^n,?_⟩
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, mul_pow,
      pow_right_comm y n p,hy,← sub_mul]
    exact dvd_mul_of_dvd_left h _

theorem root_hom [Fact p.Prime] (i : R →+* S) (t : R) (hd : t^p ∣ (p:R))
    (hb : Function.Bijective (frobeniusModPow p hd)) :
    ∃ F : R →+* S ⧸ Ideal.span {i t},
      ∀ r, F (r^p) = Ideal.Quotient.mk (Ideal.span {i t}) (i r) := by
  let e := RingEquiv.ofBijective _ hb
  let q := Ideal.Quotient.mk (Ideal.span {i t})
  let g := Ideal.Quotient.lift (Ideal.span {t}) (q.comp i) fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (map_dvd i (Ideal.mem_span_singleton.mp ha)))
  refine ⟨g.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {t^p}))),fun r ↦ ?_⟩
  change g (e.symm (Ideal.Quotient.mk (Ideal.span {t^p}) (r^p))) = _
  rw [← frobeniusModPow_mk hd]
  change g (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  rfl

/-- Send a relation down one level by inverse Frobenius. Only a single
power of w is lost, regardless of the degrees of either polynomial. -/
theorem descend (p : ℕ) [Fact p.Prime] (i : R →+* S) (w : R)
    (hd : (w^2)^p ∣ (p:R)) (hb : Function.Bijective (frobeniusModPow p hd))
    (hw : IsRegular (i w)) (f g : R) (x : S) (hx : i g * x = i f)
    (a b c : R[X])
    (h : C (w^p) * (a^p - (C (w^2))^p * b) =
      (C (g^p) * X - C (f^p)) * c) :
    i w ∣ a.eval₂ i (x^p) := by
  obtain ⟨F,hF⟩ := root_hom i _ hd hb
  let q := Ideal.Quotient.mk (Ideal.span {i (w^2)})
  let G := eval₂RingHom F (q x)
  have hc (r : R) : G (C (r^p)) = q (i r) := (eval₂_C _ _).trans (hF r)
  have hX : G X = q x := eval₂_X _ _
  have H : ∀ e : R[X], G (e^p) = q (e.eval₂ i (x^p)) := by
    intro e
    induction e using Polynomial.induction_on' with
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial,mul_pow,← map_pow, map_mul,hc,pow_right_comm X n p,
        map_pow G,map_pow G,hX,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul q,map_pow q,map_pow q]
    | add a b ha hb =>
      obtain ⟨z,hz⟩ := (Commute.all a b).exists_add_pow_prime_eq (Fact.out : p.Prime)
      have hzero : (p : S ⧸ Ideal.span {i (w^2)}) = 0 := by
        rw [← map_natCast q, ← map_natCast i]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (map_dvd i ((dvd_pow_self _ (Fact.out : p.Prime).ne_zero).trans hd)))
      rw [hz,map_add,map_mul,map_mul,map_mul,map_natCast,hzero,zero_mul,zero_mul,zero_mul,add_zero,map_add,ha,hb,eval₂_add,map_add]
  have hh := congrArg G h
  have hz : q (i (w^2)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  rw [map_mul,hc,map_sub,H,map_mul,← map_pow,hc,hz,zero_mul,sub_zero,
      map_mul,map_sub,map_mul,hc,hX,hc,← map_mul q (i g),hx,sub_self,zero_mul,← map_mul q] at hh
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  rw [map_pow,sq,mul_assoc] at ht
  exact ⟨t,hw.left ht⟩

end LocalPerfectoid.ScottishBook.Step
end
