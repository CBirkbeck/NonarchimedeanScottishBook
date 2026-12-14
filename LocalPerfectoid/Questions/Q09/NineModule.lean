module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

public section

/-!
# A module detecting one new denominator

For a pair of prime elements X, Y with (X,Y) prime, take the quotient of S localized
at (X) by the copy of S localized at (X,Y). The X-action is injective and misses
the class of 1/Y. Nevertheless every localization at a denominator divisible by
neither X nor Y, or by both, is a quotient of this module.

The argument only needs a Noetherian domain. The multiplicity calculation takes
place in the domain S/(X), where the image of Y is a nonunit.
-/

namespace ScottishNine

universe u
variable {S : Type u} [CommRing S] [IsDomain S]
variable {X Y : S}

omit [IsDomain S] in
private theorem decompose_mod_X [IsNoetherianRing S] (hX : Prime X)
    (hI : (Ideal.span ({X,Y} : Set S)).IsPrime) {s : S} (hs : ¬ X ∣ s) :
    ∃ (k : ℕ) (c b : S), c ∉ Ideal.span ({X,Y} : Set S) ∧ s = X * b + Y ^ k * c := by
  let P := Ideal.span ({X} : Set S)
  have hP : P.IsPrime := (Ideal.span_singleton_prime hX.ne_zero).mpr hX
  let f := Ideal.Quotient.mk P
  have hfx : f X = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hn : ¬IsUnit (f Y) := by
    intro hy
    obtain ⟨z, hz⟩ := hy.exists_right_inv
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    have he : f 1 = f (Y * w) := by rw [map_one, map_mul]; exact hz.symm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp he)
    exact hI.one_notMem (Ideal.mem_span_pair.mpr ⟨b, w, by
      rw [hb, mul_comm w, sub_add_cancel]⟩)
  have hs' : f s ≠ 0 := fun h ↦ hs (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨c, hc, hnc⟩ := (FiniteMultiplicity.of_not_isUnit hn hs').exists_eq_pow_mul_and_not_dvd
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
  let k := multiplicity (f Y) (f s)
  have he : f s = f (Y ^ k * d) := by rw [map_mul, map_pow]; exact hc
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  refine ⟨k, d, b, ?_, sub_eq_iff_eq_add.mp hb⟩
  intro hd
  obtain ⟨v, w, hw⟩ := Ideal.mem_span_pair.mp hd
  apply hnc
  refine ⟨f w, ?_⟩
  change f d = _
  rw [← hw, map_add, map_mul, hfx, mul_zero, zero_add, map_mul, mul_comm]

/-- The submodule of fractions admitting a denominator outside the larger prime. -/
private def localPart (I : Ideal S) (hi : I.IsPrime)
    (B : Type u) [CommRing B] [Algebra S B] : Submodule S B where
  carrier := {z | ∃ s ∉ I, ∃ c : S, s • z = algebraMap S B c}
  zero_mem' := ⟨1, hi.one_notMem, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, c, hc⟩ ⟨t, ht, d, hd⟩
    refine ⟨s*t, fun h ↦ (hi.mem_or_mem h).elim hs ht, t*c+s*d, ?_⟩
    rw [smul_add, mul_smul, smul_comm s t x, hc, mul_smul, hd, Algebra.smul_def,
      Algebra.smul_def, map_add, map_mul, map_mul]
  smul_mem' := by
    rintro r x ⟨s, hs, c, hc⟩
    exact ⟨s, hs, r*c, by rw [smul_comm, hc, Algebra.smul_def, map_mul]⟩

section Abstract

variable {M : Type u} [AddCommGroup M] [Module S M]

omit [IsDomain S] in
private theorem y_torsion_mod_X [IsNoetherianRing S] (hX : Prime X)
    (hI : (Ideal.span ({X,Y} : Set S)).IsPrime)
    (hinj : ∀ c ∉ Ideal.span ({X,Y} : Set S), Function.Injective fun m : M ↦ c • m)
    (hsur : ∀ c : S, ¬ X ∣ c → Function.Surjective fun m : M ↦ c • m)
    (htor : ∀ m : M, ∃ s : S, ¬ X ∣ s ∧ s • m = 0) (m : M) :
    ∃ (k : ℕ) (w : M), Y ^ k • m = X • w := by
  obtain ⟨s, hs, hsm⟩ := htor m
  obtain ⟨k, c, b, hc, he⟩ := decompose_mod_X hX hI hs
  have hnc : ¬ X ∣ c := by
    rintro ⟨v, hv⟩
    exact hc (Ideal.mem_span_pair.mpr ⟨v, 0, by rw [hv, mul_comm, zero_mul, add_zero]⟩)
  obtain ⟨w, hw⟩ := hsur c hnc (-(b • m))
  change c • w = -(b • m) at hw
  refine ⟨k, w, hinj c hc ?_⟩
  change c • Y ^ k • m = c • X • w
  rw [smul_comm, smul_comm c X, hw, smul_neg]
  rw [he, add_smul, mul_smul, mul_smul, add_comm] at hsm
  exact add_eq_zero_iff_eq_neg.mp hsm

omit [IsDomain S] in
private theorem y_torsion_mod_power
    (hy : ∀ m : M, ∃ (k : ℕ) (w : M), Y ^ k • m = X • w)
    (e : ℕ) (m : M) : ∃ (k : ℕ) (w : M), Y ^ k • m = X ^ e • w := by
  induction e with
  | zero => exact ⟨0, m, by simp⟩
  | succ e ih =>
    obtain ⟨k, w, hw⟩ := ih
    obtain ⟨l, z, hz⟩ := hy w
    refine ⟨l+k, z, ?_⟩
    rw [pow_add, mul_smul, hw, smul_comm, hz, pow_succ, mul_smul]

private theorem clear_denominator [IsNoetherianRing S] (hX : Prime X)
    (hY : Prime Y) (hXY : ¬ X ∣ Y)
    (hsur : ∀ c : S, ¬ X ∣ c → Function.Surjective fun m : M ↦ c • m)
    (hy : ∀ m : M, ∃ (k : ℕ) (w : M), Y ^ k • m = X • w)
    (a : S) (ha : X ∣ a → Y ∣ a) (m : M) :
    ∃ (k : ℕ) (n : M), a ^ k • (a • n - m) = 0 := by
  by_cases h0 : a = 0
  · exact ⟨1, 0, by simp [h0]⟩
  by_cases hxa : X ∣ a
  · obtain ⟨b, he, hb⟩ := (FiniteMultiplicity.of_prime_left hX h0).exists_eq_pow_mul_and_not_dvd
    let e := multiplicity X a
    have hyb : Y ∣ b := by
      have hya := ha hxa
      rw [he, hY.dvd_mul] at hya
      exact hya.resolve_left fun h ↦ hXY (hY.irreducible.dvd_symm hX.irreducible
        (hY.dvd_of_dvd_pow h))
    obtain ⟨k, w, hw⟩ := y_torsion_mod_power hy e m
    obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd hyb k
    obtain ⟨n, hn⟩ := hsur (b ^ (k+1)) (fun h ↦ hb (hX.dvd_of_dvd_pow h)) (c • w)
    change b ^ (k+1) • n = c • w at hn
    have he' : a = X ^ e * b := he
    refine ⟨k, n, ?_⟩
    rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_succ, he', mul_pow, mul_smul, hn,
      mul_pow, mul_smul, hc, mul_smul, smul_comm (Y ^ k) c, hw,
      smul_comm c (X ^ e), pow_succ, mul_smul]
  · obtain ⟨n, hn⟩ := hsur a hxa m
    change a • n = m at hn
    exact ⟨0, n, by rw [hn, sub_self, smul_zero]⟩

end Abstract

/-- A module on which X acts injectively but not surjectively. For every a whose
divisibility by X implies divisibility by Y, the localization map M → M[1/a]
is surjective, expressed here by clearing denominators for a single division. -/
theorem exists_nine_module [IsNoetherianRing S] (X Y : S) (hX : Prime X)
    (hY : Prime Y) (hXY : ¬ X ∣ Y) (hI : (Ideal.span ({X,Y} : Set S)).IsPrime) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module S M),
      Function.Injective (fun m : M ↦ X • m) ∧
      ¬ Function.Surjective (fun m : M ↦ X • m) ∧
      ∀ a : S, (X ∣ a → Y ∣ a) → ∀ m : M, ∃ (k : ℕ) (n : M), a ^ k • (a • n - m) = 0 := by
  let P := Ideal.span ({X} : Set S)
  have hP : P.IsPrime := (Ideal.span_singleton_prime hX.ne_zero).mpr hX
  let B := Localization.AtPrime P
  let f := algebraMap S B
  let I := Ideal.span ({X,Y} : Set S)
  let N := localPart I hI B
  let M := B ⧸ N
  let q := N.mkQ
  have hf : Function.Injective f := IsLocalization.injective B P.primeCompl_le_nonZeroDivisors
  have hfx : f X ≠ 0 := (map_ne_zero_iff f hf).mpr hX.ne_zero
  have hden (v : B) : ∃ s : S, ¬ X ∣ s ∧ ∃ b : S, s • v = f b := by
    obtain ⟨⟨b,s⟩,h⟩ := IsLocalization.surj P.primeCompl v
    exact ⟨s, fun h ↦ s.property (Ideal.mem_span_singleton.mpr h), b, by
      rw [Algebra.smul_def, mul_comm]; exact h⟩
  have hdiv (v : B) (b : S) (h : X • v = f b) : X ∣ b := by
    obtain ⟨s, hs, r, hr⟩ := hden v
    have he : s * b = X * r := by
      apply hf
      rw [map_mul, map_mul, ← h, ← hr]
      change algebraMap S B s * (X • v) = algebraMap S B X * (s • v)
      rw [← Algebra.smul_def, ← Algebra.smul_def, smul_comm]
    exact (hX.dvd_mul.mp ⟨r, he⟩).resolve_left hs
  have hkernel (v : B) : q v = 0 ↔ ∃ s ∉ I, ∃ b : S, s • v = f b :=
    Submodule.Quotient.mk_eq_zero N
  have hq : Function.Surjective q := Submodule.Quotient.mk_surjective N
  have hsur (c : S) (hc : ¬ X ∣ c) : Function.Surjective (fun m : M ↦ c • m) := by
    intro m
    obtain ⟨v, rfl⟩ := hq m
    let s : P.primeCompl := ⟨c, fun h ↦ hc (Ideal.mem_span_singleton.mp h)⟩
    refine ⟨q (IsLocalization.mk' B 1 s * v), ?_⟩
    change c • q _ = q v
    rw [← map_smul, Algebra.smul_def, ← mul_assoc,
      show algebraMap S B c * IsLocalization.mk' B 1 s = _ from IsLocalization.mk'_spec' B 1 s,
      map_one, one_mul]
  have hinj (c : S) (hc : c ∉ I) : Function.Injective (fun m : M ↦ c • m) := by
    intro m n h
    obtain ⟨v, hv⟩ := hq (m-n)
    suffices q v = 0 from sub_eq_zero.mp (hv.symm.trans this)
    have he : q (c • v) = 0 := by rw [map_smul, hv, smul_sub, sub_eq_zero]; exact h
    obtain ⟨s, hs, b, hb⟩ := (hkernel _).mp he
    exact (hkernel v).mpr ⟨s*c, fun h ↦ (hI.mem_or_mem h).elim hs hc, b, by rw [mul_smul, hb]⟩
  have htor (m : M) : ∃ s : S, ¬ X ∣ s ∧ s • m = 0 := by
    obtain ⟨v, rfl⟩ := hq m
    obtain ⟨s, hs, r, hr⟩ := hden v
    refine ⟨s, hs, ?_⟩
    rw [← map_smul]
    exact (hkernel _).mpr ⟨1, hI.one_notMem, r, by rw [one_smul, hr]⟩
  refine ⟨M, inferInstance, inferInstance, ?_, ?_,
    clear_denominator hX hY hXY hsur (y_torsion_mod_X hX hI hinj hsur htor)⟩
  · intro m n h
    obtain ⟨v, hv⟩ := hq (m-n)
    suffices q v = 0 from sub_eq_zero.mp (hv.symm.trans this)
    have he : q (X • v) = 0 := by rw [map_smul, hv, smul_sub, sub_eq_zero]; exact h
    obtain ⟨s, hs, b, hb⟩ := (hkernel _).mp he
    rw [smul_comm] at hb
    obtain ⟨c, rfl⟩ := hdiv _ _ hb
    refine (hkernel _).mpr ⟨s, hs, c, ?_⟩
    rw [map_mul, Algebra.smul_def X] at hb
    exact mul_left_cancel₀ hfx hb
  · intro hh
    let sY : P.primeCompl := ⟨Y, fun h ↦ hXY (Ideal.mem_span_singleton.mp h)⟩
    let u := IsLocalization.mk' B 1 sY
    have hu : Y • u = f 1 := by rw [Algebra.smul_def]; exact IsLocalization.mk'_spec' B 1 sY
    obtain ⟨m, hm⟩ := hh (q u)
    obtain ⟨v, rfl⟩ := hq m
    have he : q (u - X • v) = 0 := by rw [map_sub, map_smul, sub_eq_zero]; exact hm.symm
    obtain ⟨s, hs, c, hc⟩ := (hkernel _).mp he
    have hXv : X • (s • Y • v) = f (s - Y*c) := by
      have h := congrArg (fun z : B ↦ Y • z) hc
      change Y • s • (u - X • v) = Y • f c at h
      rw [smul_comm Y s, smul_sub, hu, smul_comm Y X, smul_sub, smul_comm s X,
        Algebra.smul_def s, map_one, mul_one, Algebra.smul_def Y (f c)] at h
      rw [map_sub, map_mul]
      exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp h).symm
    obtain ⟨b, hb⟩ := hdiv _ _ hXv
    exact hs (Ideal.mem_span_pair.mpr ⟨b, c, by
      rw [mul_comm b, mul_comm c, ← hb, sub_add_cancel]⟩)

end ScottishNine
