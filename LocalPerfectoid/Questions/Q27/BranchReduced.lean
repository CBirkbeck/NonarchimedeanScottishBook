module

public import TauCeti.RingTheory.Affinoid.Subdomain.Flat
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Detecting reducedness on the open locus of principal maximal ideals -/

public section
namespace ScottishTwentySeven
open scoped nonZeroDivisors

variable {B : Type} [CommRing B]

/-- If a maximal ideal is principal after inverting an element outside it,
with a regular generator, the nilradical vanishes there. -/
theorem nil_le_mul (q : Ideal B) [hq : q.IsMaximal] (s t : B)
    (hs : s ∉ q) (ht : t ∈ q) (hr : t = 0 ∨ t ∈ B⁰)
    (h : ∀ y ∈ q, t ∣ s * y) : nilradical B ≤ q * nilradical B := by
  intro x hx
  have hy : x ∈ q := hq.isPrime.isRadical (Ideal.radical_mono bot_le hx)
  have hz : s * x ∈ q * nilradical B := by
    obtain ⟨z, hz⟩ := h x hy
    rw [hz]
    rcases hr with rfl | hr
    · rw [zero_mul]
      exact zero_mem _
    refine Ideal.mul_mem_mul ht (mem_nilradical.mpr ?_)
    obtain ⟨m, hm⟩ := mem_nilradical.mp ((nilradical B).mul_mem_left s hx)
    rw [hz, mul_pow] at hm
    exact ⟨m, (pow_mem hr m).1 _ hm⟩
  obtain ⟨b, a, ha, he⟩ := hq.exists_inv hs
  have hmul := (q * nilradical B).add_mem
    ((q * nilradical B).mul_mem_left b hz) (Ideal.mul_mem_mul ha hx)
  rwa [← mul_assoc, ← add_mul, he, one_mul] at hmul

/-- If the complementary locus is cut out by a nonzerodivisor, then
there is no nilradical anywhere. -/
theorem reduced_of_principal_off [IsNoetherianRing B] [IsJacobsonRing B]
    (e : B) (he : e ∈ B⁰)
    (h : ∀ (q : Ideal B), q.IsMaximal → e ∉ q → ∃ s t : B, s ∉ q ∧ t ∈ q ∧
      (t = 0 ∨ t ∈ B⁰) ∧ ∀ y ∈ q, t ∣ s * y) : IsReduced B := by
  have he' : e ∈ (nilradical B).annihilator.radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro q ⟨hle, hq⟩
    by_contra hn
    obtain ⟨s, t, hs, ht, hr, hst⟩ := h q hq hn
    obtain ⟨r, hrq, hrn⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      q (nilradical B) (IsNoetherian.noetherian _) (nil_le_mul q s t hs ht hr hst)
    have hr' := hle (Submodule.mem_annihilator.mpr hrn)
    have h1 := q.sub_mem hr' hrq
    rw [sub_sub_cancel] at h1
    exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)
  obtain ⟨m, hm⟩ := he'
  rw [isReduced_iff]
  intro x hx
  exact (pow_mem he m).1 x (Submodule.mem_annihilator.mp hm x (mem_nilradical.mpr hx))

end ScottishTwentySeven
