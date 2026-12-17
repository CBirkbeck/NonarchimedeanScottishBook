module
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced
public import LocalPerfectoid.Questions.Q20.SwanGeneral
public import LocalPerfectoid.Questions.Q20.Geometric
public import LocalPerfectoid.Questions.Q20.SwanLocalization
public import LocalPerfectoid.Questions.Q20.SwanGeneric
public import LocalPerfectoid.Questions.Q20.CompletionCriterion
public import LocalPerfectoid.Questions.Q20.ContentResidue
public import LocalPerfectoid.Questions.Q20.FiniteEnvelope
public import TauCeti.RingTheory.Perfectoid.Integral.Completion

/-! # Integral Swan extensions and the generic fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.IntegralSwan
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra.IsIntegral R S] [IsIntegralPerfectoid p R]

include p R in
lemma residues (q : Ideal S) [q.IsPrime] : PerfectField q.ResidueField := by
  let r := q.under R
  have : q.LiesOver r := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver r q
  have := Content.perfect_residue p r
  exact Algebra.IsAlgebraic.perfectField r.ResidueField

section
variable [Algebra S B] [IsReduced B]
local notation "j" => algebraMap S B

/-- In an injective reduced extension, a p-th root with a power of p as
denominator already lies in the Swan algebra. -/
theorem descend_root (R : Type) [CommRing R] [IsIntegralPerfectoid p R]
    [Algebra R S] [Algebra.IsIntegral R S] (hi : Function.Injective j)
    (hs : SwanSeminormal S) {x : B} (hx : x ^ p ∈ (j).range)
    {v : S} {n : ℕ} (hv : v ∣ (p : S) ^ n) (hxv : j v * x ∈ (j).range) : x ∈ (j).range := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hxv
  have hx' : IsIntegral S x := .of_pow hp.out.pos (ha ▸ isIntegral_algebraMap (x := a))
  let E := Algebra.adjoin S {x}
  have : Module.Finite S E := Algebra.finite_adjoin_simple_of_isIntegral hx'
  have : IsReduced E := by
    refine ⟨fun z hz ↦ Subtype.ext (IsReduced.eq_zero (z : B) ?_)⟩
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, congrArg Subtype.val hn⟩
  let y : E := ⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have ha' : algebraMap S E a = y ^ p := Subtype.ext ha
  have hb' : algebraMap S E b = algebraMap S E v * y := Subtype.ext hb
  have hin : Function.Injective (algebraMap S E) := fun _ _ e ↦ hi (congrArg Subtype.val e)
  suffices ∃ c, algebraMap S E c = y by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, congrArg Subtype.val hc⟩
  apply Descent.geometric hin hs (residues (R := R) (p := p))
  intro K _ _ f g e
  have eq (c : S) : f (algebraMap S E c) = g (algebraMap S E c) := DFunLike.congr_fun e c
  by_cases h : f (algebraMap S E v) = 0
  · have hz := map_dvd (f.comp (algebraMap S E)) hv
    rw [map_pow, map_natCast, RingHom.comp_apply, h, zero_dvd_iff] at hz
    have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (IsReduced.eq_zero _ ⟨n, hz⟩)
    apply frobenius_inj K p
    rw [frobenius_def, frobenius_def, ← map_pow, ← map_pow, ← ha', eq]
  · have h' := eq b
    rw [hb', map_mul, map_mul, ← eq] at h'
    exact mul_left_cancel₀ h h'

private lemma large_powers (hi : Function.Injective j) (hs : SwanSeminormal S)
    (x : B) (n : ℕ) (h : ∀ m ≥ n, x ^ m ∈ (j).range) : x ∈ (j).range := by
  induction n with
  | zero => simpa using h 1 (by decide)
  | succ n ih =>
    apply ih
    intro m hm
    by_cases he : m = 0
    · simp [he]
    obtain ⟨a, ha⟩ := h (m * 2) (by omega)
    obtain ⟨b, hb⟩ := h (m * 3) (by omega)
    rw [pow_mul] at ha hb
    obtain ⟨z, h₂, h₃⟩ := hs a b
      (hi (by rw [map_pow, map_pow, ha, hb, ← pow_mul (x ^ m), ← pow_mul (x ^ m)]))
    exact ⟨z, Solvable.swan_unique (by rw [← map_pow, h₂, ha]) (by rw [← map_pow, h₃, hb])⟩

/-- Bounded denominators for powers give a uniform conductor after scaling
once by v, even if the extension of lattices is infinite. -/
lemma scale {T : Type} [CommRing T] [Algebra T B] (hi : Function.Injective j)
    (hs : SwanSeminormal S) (v : S) [IsLocalization.Away v B]
    (hT : ∀ t : T, j v * algebraMap T B t ∈ (j).range)
    {x : B} (hx : IsIntegral T x) : j v * x ∈ (j).range := by
  let E := Algebra.adjoin T {x}
  have : Module.Finite T E := Algebra.finite_adjoin_simple_of_isIntegral hx
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := T) (M := ↥E)
  choose d a ha using fun i ↦ IsLocalization.Away.surj v (g i : B)
  let N := Finset.univ.sup d
  have clear (i) : j v ^ N * (g i : B) ∈ (j).range := by
    have h : d i ≤ N := Finset.le_sup (f := d) (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, mul_comm (j v ^ d i), ha]
    exact mul_mem (pow_mem (RingHom.mem_range_self _ _) _) (RingHom.mem_range_self _ _)
  have bounded (z : E) (t : T) : j v ^ (N + 1) * (algebraMap T B t * z.val) ∈ (j).range := by
    have hz : z ∈ Submodule.span T (Set.range g) := hg.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction generalizing t with
    | mem z h =>
      obtain ⟨i, rfl⟩ := h
      rw [pow_succ', mul_mul_mul_comm]
      exact mul_mem (hT _) (clear _)
    | zero => simp
    | add z w _ _ hz hw =>
      rw [Subalgebra.coe_add, mul_add, mul_add]
      exact add_mem (hz t) (hw t)
    | smul c z _ hz =>
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc (algebraMap T B t), ← map_mul]
      exact hz _
  apply large_powers hi hs _ (N + 1)
  intro m hm
  let y : E := ⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have h := bounded (y ^ m) 1
  rw [map_one, one_mul, Subalgebra.coe_pow] at h
  rw [mul_pow, ← Nat.sub_add_cancel hm, pow_add, mul_assoc, Nat.sub_add_cancel hm]
  exact mul_mem (pow_mem (RingHom.mem_range_self _ _) _) h

end

/-- Descent from a ring of integral elements to the original lattice.
Only one small multiple of this ring has to be in the lattice. -/
theorem descend_frobenius (R : Type) [CommRing R] [IsIntegralPerfectoid p R]
    [Algebra R S] [Algebra.IsIntegral R S] [Algebra S B] [IsReduced B]
    (hi : Function.Injective (algebraMap S B)) (hs : SwanSeminormal S)
    (v w : S) (hd : v ^ p ∣ (p : S)) (hw : w ^ p = v)
    (hu : IsUnit (algebraMap S B v))
    {T : Type} [CommRing T] [Algebra T B] (L : Subalgebra T B)
    (hL : ∀ s, algebraMap S B s ∈ L)
    (hm : ∀ z ∈ L, algebraMap S B v * z ∈ (algebraMap S B).range)
    (hr : ∀ x : L, ∃ y : L, (p : L) ∣ x - y ^ p) :
    Function.Bijective (frobeniusModPow p hd) := by
  let j := algebraMap S B
  constructor
  · rw [frobeniusModPow_injective_iff]
    rintro a ⟨b, hb⟩
    obtain ⟨x, hx⟩ := (show j v ∣ j a from hu.dvd)
    have he : j b = x ^ p := by
      apply (hu.pow p).mul_left_cancel
      change j v ^ p * j b = j v ^ p * x ^ p
      rw [← map_pow, ← map_mul, ← hb, map_pow, map_pow, ← mul_pow, ← hx]
    obtain ⟨z, hz⟩ := descend_root (p := p) R hi hs (x := x) ⟨b, he⟩
      (n := 1) (v := v) (by rw [pow_one]; exact (dvd_pow_self v hp.out.ne_zero).trans hd) ⟨a, hx⟩
    exact ⟨z, hi (by rw [map_mul, hz]; exact hx)⟩
  · rw [frobeniusModPow_surjective_iff]
    apply Kummer.good_lift hp.out hw hd
    intro a
    obtain ⟨y, z, he⟩ := hr ⟨j a, hL a⟩
    have e : j a - (y : B) ^ p = (p : B) * (z : B) := by
      have h := congrArg L.val he
      rw [map_sub, map_pow, map_mul, map_natCast] at h
      exact h
    have hh : v ^ 2 ∣ (p : S) := (pow_dvd_pow _ hp.out.two_le).trans hd
    obtain ⟨t, ht⟩ := hh
    obtain ⟨b, hb⟩ := hm z z.property
    have eq : j (v * (t * b)) = j a - (y : B) ^ p := by
      change j b = j v * (z : B) at hb
      rw [e, ← map_natCast j, ht, map_mul, map_mul, map_mul, hb, map_pow]
      ring
    have hy : (y : B) ^ p ∈ j.range :=
      ⟨a - v * (t * b), by rw [map_sub, eq, sub_sub_cancel]⟩
    obtain ⟨c, hc⟩ := descend_root (p := p) R hi hs hy (v := v) (n := 1)
      (by rw [pow_one]; exact (dvd_pow_self v hp.out.ne_zero).trans hd) (hm y y.property)
    exact ⟨c, t * b, hi (by rw [map_sub, map_pow, hc]; exact eq.symm)⟩

private theorem generic_fibre (R : Type) [CommRing R] [IsIntegralPerfectoid p R]
    [Algebra R S] [Algebra.IsIntegral R S] (hs : SwanSeminormal S)
    {π ρ : R} (hd : π ^ p ∣ (p : R)) (hw : ρ ^ p = π) (hpπ : (p : R) ∣ π ^ p)
    [IsAdicComplete (Ideal.span {π}) R] (hπ : π ∈ R⁰)
    (hv : algebraMap R S π ∈ S⁰)
    (hd' : algebraMap R S π ^ p ∣ (p : S)) :
    Function.Bijective (frobeniusModPow p hd') := by
  let A := Localization.Away π
  let : UniformSpace A := awayUniformSpace π A
  let : IsUniformAddGroup A := isUniformAddGroup_awayUniformSpace (π := π)
  let : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  have h := hasBasis_nhds_zero_awayTopology (π := π) (A := A)
  let : IsTateRing A := isTateRing_of_hasBasis h
  let : CompleteSpace A := completeSpace_of_hasBasis h hπ
  let : T2Space A := t2Space_of_hasBasis h hπ
  have hf := IsIntegralPerfectoid.frobeniusModPow_bijective hd
  have : IsPerfectoidTateRing p A := isPerfectoidTateRing_of_bijective_frobeniusModPow h hπ hf
  have hu : IsUnit (p : A) := by
    rw [← map_natCast (algebraMap R A)]
    apply isUnit_of_dvd_unit (map_dvd (algebraMap R A) hpπ)
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit π).pow _
  let v := algebraMap R S π
  let M := Submonoid.powers π
  let N := Algebra.algebraMapSubmonoid S M
  let B := Localization N
  have hN : N = Submonoid.powers v := Submonoid.map_powers _ _
  have : IsLocalization.Away v B := by
    change IsLocalization (Submonoid.powers v) B
    rw [← hN]
    exact Localization.isLocalization
  let g : A →+* B := IsLocalization.map B (algebraMap R S)
    (show M ≤ N.comap (algebraMap R S) from M.le_comap_map)
  let := g.toAlgebra
  have : Algebra.IsIntegral A B := ⟨isIntegral_localization (M := M)⟩
  have hj : Function.Injective (algebraMap S B) :=
    IsLocalization.injective B (Submonoid.powers_le.mpr hv)
  have hB : SwanSeminormal B := Ordinary.swan_localization (Submonoid.powers v) hs
  have : IsReduced B := reduced_of_swan hB
  have comm (r : R) : g (algebraMap R A r) = algebraMap S B (algebraMap R S r) :=
    IsLocalization.map_eq _ _
  obtain ⟨u, hu'⟩ := exists_parameter A
  apply descend_frobenius R hj hs v (algebraMap R S ρ) hd'
    (by rw [← map_pow, hw]) (IsLocalization.Away.algebraMap_isUnit v) (plus A B)
  · intro s
    let f : R →+* powerBoundedSubring A := (algebraMap R A).codRestrict _ (fun r ↦ by
      apply mem_powerBoundedSubring.mpr
      apply isPowerBounded_iff.mpr
      apply (isBounded_range_algebraMap_of_hasBasis h).subset
      rintro _ ⟨n, rfl⟩
      exact ⟨r ^ n, map_pow _ _ _⟩)
    let := f.toAlgebra
    have : IsScalarTower R (powerBoundedSubring A) B :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (comm r).symm
    exact ((Algebra.IsIntegral.isIntegral (R := R) s).algebraMap (B := B)).tower_top
  · intro z hz
    apply scale hj hs v (T := powerBoundedSubring A) _ (show IsIntegral _ z from hz)
    intro t
    obtain ⟨a, ha⟩ := algebraMap_mul_mem_range_of_isPowerBounded h hp.out.one_lt hπ
      ((frobeniusModPow_injective_iff hd).mp hf.1) (mem_powerBoundedSubring.mp t.property)
    refine ⟨algebraMap R S a, ?_⟩
    rw [← comm, ha, map_mul, comm]
    rfl
  · exact (completion_iff_mod_p u hu' hu).mp
      (LocalPerfectoid.ScottishBook.problem20 p A B hB u hu')

/-- The p-adic completion of a p-torsion-free integral Swan algebra over a
p-torsion-free integral perfectoid ring is integral perfectoid. -/
theorem completion_regular (R : Type) [CommRing R] [IsIntegralPerfectoid p R]
    [Algebra R S] [Algebra.IsIntegral R S] (hR : (p : R) ∈ R⁰) (hS : (p : S) ∈ S⁰)
    (hs : SwanSeminormal S) :
    IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : S)}) S) := by
  obtain ⟨D⟩ := Kummer.data_of_integral p R
  let π := D.t 1
  have he : (p : R) = (D.e : R) * π ^ p := by rw [show π ^ p = _ from D.roots 0, D.base]
  have hd : π ^ p ∣ (p : R) := ⟨D.e, he.trans (mul_comm _ _)⟩
  have ht : (p : R) ∣ π ^ p := by rw [he]; exact (Units.mul_left_dvd).mpr (dvd_refl _)
  have hπ : π ∈ R⁰ := by
    obtain ⟨b, hb⟩ := (dvd_pow_self π hp.out.ne_zero).trans hd
    rw [hb] at hR
    exact (mul_mem_nonZeroDivisors.mp hR).1
  have : IsAdicComplete (Ideal.span {π} ^ p) R := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd ht
  have : IsAdicComplete (Ideal.span {π}) R := IsAdicComplete.of_pow hp.out.ne_zero
  let v := algebraMap R S π
  have hd' : v ^ p ∣ (p : S) := by
    simpa only [map_pow, map_natCast] using map_dvd (algebraMap R S) hd
  have ht' : (p : S) ∣ v ^ p := by
    simpa only [map_pow, map_natCast] using map_dvd (algebraMap R S) ht
  have hv : v ∈ S⁰ := by
    obtain ⟨b, hb⟩ := (dvd_pow_self v hp.out.ne_zero).trans hd'
    rw [hb] at hS
    exact (mul_mem_nonZeroDivisors.mp hS).1
  have hf := generic_fibre R hs hd (D.roots 1) ht hπ hv hd'
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow hv hd' hf
  refine .of_ringEquiv (AdicCompletion.equivOfPowLe
    (I := Ideal.span {v}) (J := Ideal.span {(p : S)}) ⟨p, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact ht'
  · rw [pow_one, Ideal.span_singleton_le_span_singleton]
    exact (dvd_pow_self v hp.out.ne_zero).trans hd'

/-- The source can have arbitrary p-torsion. -/
theorem completion (R : Type) [CommRing R] [IsIntegralPerfectoid p R]
    [Algebra R S] [Algebra.IsIntegral R S] (hS : (p : S) ∈ S⁰) (hs : SwanSeminormal S) :
    IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : S)}) S) := by
  obtain ⟨D⟩ := Kummer.data_of_integral p R
  let π := D.t 1
  have he : (p : R) = (D.e : R) * π ^ p := by rw [show π ^ p = _ from D.roots 0, D.base]
  have hd : π ^ p ∣ (p : R) := ⟨D.e, he.trans (mul_comm _ _)⟩
  have ht : (p : R) ∣ π ^ p := by rw [he]; exact (Units.mul_left_dvd).mpr (dvd_refl _)
  have : IsAdicComplete (Ideal.span {π} ^ p) R := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd ht
  have : IsAdicComplete (Ideal.span {π}) R := IsAdicComplete.of_pow hp.out.ne_zero
  let T := Submodule.torsion' R R (Submonoid.powers π)
  have : IsIntegralPerfectoid p (R ⧸ T) := isIntegralPerfectoid_quotient_torsion'_powers hd
  have hreg : (p : R ⧸ T) ∈ (R ⧸ T)⁰ := by
    rw [← map_natCast (Ideal.Quotient.mk T), he, map_mul, map_pow]
    exact mul_mem ((D.e.isUnit.map _).mem_nonZeroDivisors)
      (pow_mem (Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers π) p)
  have hv : algebraMap R S π ∈ S⁰ := by
    rw [← map_natCast (algebraMap R S), he, map_mul, map_pow] at hS
    exact (pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp (mul_mem_nonZeroDivisors.mp hS).2
  let f := Ideal.Quotient.lift T (algebraMap R S) (by
    intro r hr
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (Submodule.mem_torsion'_iff (Submonoid.powers π) r).mp hr
    change π ^ n * r = 0 at hn
    exact (mem_nonZeroDivisors_iff.mp (pow_mem hv n)).1 _
      (by rw [← map_pow, ← map_mul, hn, map_zero]))
  let := f.toAlgebra
  have : IsScalarTower R (R ⧸ T) S := IsScalarTower.of_algebraMap_eq fun r ↦ rfl
  have : Algebra.IsIntegral (R ⧸ T) S := Algebra.IsIntegral.tower_top R
  exact completion_regular (R ⧸ T) hreg hS hs

end ScottishTwenty.IntegralSwan
end
