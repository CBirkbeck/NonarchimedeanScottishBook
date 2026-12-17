module
public import LocalPerfectoid.Questions.Q20.IntegralSwan

/-! # The torsion ideal and the p-torsion-free quotient of a Swan algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.IntegralSwan
open TauCeti TauCeti.Perfectoid
open scoped nonZeroDivisors

variable (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R] [IsIntegralPerfectoid p R]
    {S : Type} [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
local notation "B" => Localization.Away (p : S)
local notation "j" => algebraMap S (B)
local notation "J" => RingHom.ker (j)
local notation "C" => S ⧸ (J)

omit [Fact p.Prime] in
lemma kill (x : S) [IsReduced S] (hx : j x = 0) : (p : S) * x = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : S))
    (B) x).mp hx
  apply IsReduced.eq_zero
  refine ⟨n + 1, ?_⟩
  rw [mul_pow, pow_succ, pow_succ' x, mul_mul_mul_comm, hn, zero_mul]

include R in
/-- A p-th root on the generic fibre descends with its prescribed p-th
power, even when p has annihilator. The vertical coordinates are uniquely
determined in the perfect residue fields. -/
theorem lift_root (hs : SwanSeminormal S) (a : S) (x : B) (hx : x ^ p = j a) :
    ∃ z : S, z ^ p = a ∧ j z = x := by
  have := reduced_of_swan hs
  have : IsReduced (B) := reduced_of_swan
    (Ordinary.swan_localization (Submonoid.powers (p : S)) hs)
  let I := {q : Ideal S // q.IsPrime ∧ (p : S) ∈ q}
  let inst (q : I) : q.val.IsPrime := q.property.1
  let V := ∀ q : I, q.val.ResidueField
  let D := (B) × V
  let i := algebraMap S D
  have hi : Function.Injective i := by
    intro b c e
    apply sub_eq_zero.mp
    have h : i (b - c) = 0 := by rw [map_sub, e, sub_self]
    have hk := kill p (b - c) (congrArg Prod.fst h)
    apply SwanAscent.faithful
    funext q
    have : q.val.IsPrime := q.property
    change algebraMap S q.val.ResidueField (b - c) = algebraMap S q.val.ResidueField 0
    rw [map_zero]
    by_cases hq : (p : S) ∈ q.val
    · exact congrFun (congrArg Prod.snd h) ⟨q.val, this, hq⟩
    · exact Ideal.algebraMap_residueField_eq_zero.mpr
        ((this.mem_or_mem (show (p : S) * (b - c) ∈ q.val by
          rw [hk]; exact q.val.zero_mem)).resolve_left hq)
  have root (q : I) : ∃ y : q.val.ResidueField, y ^ p = algebraMap S _ a := by
    have : CharP q.val.ResidueField p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (algebraMap S q.val.ResidueField)]
      exact Ideal.algebraMap_residueField_eq_zero.mpr q.property.2)
    have := residues (p := p) (R := R) q.val
    have := PerfectField.toPerfectRing (K := q.val.ResidueField) p
    exact surjective_frobenius _ p _
  choose y hy using root
  let u : D := (x, y)
  have hu : u ^ p = i a := Prod.ext hx (funext hy)
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : S) x
  have hv : i ((p : S) ^ (n + 1)) * u = i ((p : S) * b) := by
    refine Prod.ext ?_ ?_
    · change j ((p : S) ^ (n + 1)) * x = j ((p : S) * b)
      rw [map_mul, map_pow, pow_succ', mul_assoc, mul_comm _ x, hb]
    · funext q
      let k := algebraMap S q.val.ResidueField
      have hz : k (p : S) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr q.property.2
      change k ((p : S) ^ (n + 1)) * y q = k ((p : S) * b)
      rw [map_mul, map_pow, hz, zero_pow (by omega : n + 1 ≠ 0), zero_mul, zero_mul]
  obtain ⟨z, hz⟩ := descend_root (p := p) R hi hs (x := u) ⟨a, hu.symm⟩
    (n := n + 1) dvd_rfl ⟨_, hv.symm⟩
  change i z = u at hz
  exact ⟨z, hi (by rw [map_pow, hz, hu]), congrArg Prod.fst hz⟩

include R in
theorem torsion_free_swan (hs : SwanSeminormal S) : SwanSeminormal (C) := by
  let f := RingHom.kerLift (j)
  have hi : Function.Injective f := RingHom.kerLift_injective _
  have hB : SwanSeminormal (B) := Ordinary.swan_localization (Submonoid.powers (p : S)) hs
  intro a b hab
  obtain ⟨x, h₂, h₃⟩ := hB (f a) (f b) (by rw [← map_pow, ← map_pow, hab])
  have h : x ^ p ∈ f.range := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    have he : x ^ p = x ^ (2 + n) := congrArg (fun m : ℕ ↦ x ^ m) hn
    rw [he]
    clear he
    clear hn
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨a, h₂.symm⟩
    | one => exact ⟨b, h₃.symm⟩
    | more n ih _ =>
      rw [← add_assoc, pow_add]
      exact mul_mem ih (show x ^ 2 ∈ f.range from ⟨a, h₂.symm⟩)
  obtain ⟨c, hc⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z, _, hz⟩ := lift_root p R hs c x hc.symm
  have hz' : f (Ideal.Quotient.mk (J) z) = x := hz
  exact ⟨Ideal.Quotient.mk (J) z, hi (by rw [map_pow, hz', h₂]), hi (by rw [map_pow, hz', h₃])⟩

include R in
theorem torsion_free_completion (hs : SwanSeminormal S) :
    IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : C)}) (C)) := by
  apply completion R _ (torsion_free_swan p R hs)
  have h : IsUnit (p : B) := by
    rw [← map_natCast (j)]
    exact IsLocalization.Away.algebraMap_isUnit _
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply RingHom.kerLift_injective (j)
  simpa only [map_mul, map_zero, map_natCast, h.mul_left_eq_zero] using
    congrArg (RingHom.kerLift (j)) hx

private lemma root_mod_p (T : Type) [CommRing T]
    [IsIntegralPerfectoid p (AdicCompletion (Ideal.span {(p : T)}) T)] (a : T) :
    ∃ y : T, (p : T) ∣ a - y ^ p := by
  let I := Ideal.span {(p : T)}
  let e := AdicCompletion.evalₐ I 1
  obtain ⟨z, t, ht⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p)
    (algebraMap T (AdicCompletion I T) a)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e z)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e t)
  have hh := congrArg e ht
  unfold e at hh hy hw
  rw [map_sub, map_pow, map_mul, map_natCast, ← hy, ← hw, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, ← map_pow, ← map_sub, ← map_natCast (Ideal.Quotient.mk _),
    ← map_mul, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hh
  change (p : T) ∣ a - y ^ p - p * w at hh
  exact ⟨y, by simpa only [sub_add_cancel] using dvd_add hh (dvd_mul_right (p : T) w)⟩

include R in
/-- Surjectivity of Frobenius before completion, even in the presence of torsion. -/
theorem roots (hs : SwanSeminormal S) (a : S) : ∃ b : S, (p : S) ∣ a - b ^ p := by
  have := reduced_of_swan hs
  have := torsion_free_completion p R hs
  obtain ⟨b, c, h⟩ := root_mod_p p (C) (Ideal.Quotient.mk (J) a)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  let k := Ideal.Quotient.mk (J)
  have hk : k (a - b ^ p - p * c) = 0 := by
    rw [map_sub, map_sub, map_pow, map_mul, map_natCast, h, sub_self]
  have hj : j (a - b ^ p - p * c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mp hk
  obtain ⟨z, hz, _⟩ := lift_root p R hs (a - b ^ p - p * c) 0
    ((zero_pow hp.out.ne_zero).trans hj.symm)
  obtain ⟨d, hd⟩ := exists_add_pow_prime_eq hp.out b z
  refine ⟨b + z, c - b * z * d, ?_⟩
  rw [hd, hz]
  ring

end ScottishTwenty.IntegralSwan
end
