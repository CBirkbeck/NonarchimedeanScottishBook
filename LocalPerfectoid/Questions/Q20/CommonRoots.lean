module

public import LocalPerfectoid.Questions.Q20.TwentyMain
public import LocalPerfectoid.Questions.Q20.SwanDivision
public import LocalPerfectoid.Questions.Q20.ContentFiber
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Swan algebras over primes with common divisors -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "j" => algebraMap A B

/-- It suffices that any two coefficients in the prime have a common
divisor in the prime and that individual coefficients admit divisors
of arbitrarily high multiplicity in the prime. -/
theorem radical_extension (hs : SwanSeminormal B) (q : Ideal A)
    (hg : ∀ a ∈ q, ∀ b ∈ q, ∃ d ∈ q, d ∣ a ∧ d ∣ b)
    (hr : ∀ a ∈ q, ∀ n : ℕ, 0 < n → ∃ d ∈ q, d ^ n ∣ a) :
    (q.map j).IsRadical := by
  have : IsReduced B := reduced_of_swan hs
  intro v hv
  obtain ⟨m, hm⟩ := hv
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have h : v ^ n ∈ Ideal.span (j '' (q : Set A)) := by
    rw [pow_succ]
    exact (q.map j).mul_mem_right _ hm
  have hc (w : B) (hw : w ∈ Ideal.span (j '' (q : Set A))) :
      ∃ a ∈ q, j a ∣ w := by
    induction hw using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨a, ha, rfl⟩ := hw
      exact ⟨a, ha, dvd_refl _⟩
    | zero => exact ⟨0, q.zero_mem, dvd_zero _⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨a, ha, ha'⟩ := h₁
      obtain ⟨b, hb, hb'⟩ := h₂
      obtain ⟨d, hd, hda, hdb⟩ := hg a ha b hb
      exact ⟨d, hd, dvd_add ((map_dvd j hda).trans ha') ((map_dvd j hdb).trans hb')⟩
    | smul r _ _ h =>
      obtain ⟨a, ha, ha'⟩ := h
      exact ⟨a, ha, dvd_mul_of_dvd_right ha' r⟩
  obtain ⟨a, ha, ha'⟩ := hc _ h
  obtain ⟨d, hd, hd'⟩ := hr a ha (n + 1) (Nat.succ_pos _)
  have he := (map_dvd j hd').trans ha'
  rw [map_pow] at he
  obtain ⟨u, hu⟩ := he
  obtain ⟨z, hz, _⟩ := hs.divide hn hu
  exact hz ▸ (q.map j).mul_mem_right z (Ideal.mem_map_of_mem _ hd)

theorem reduced_of_divisors (hs : SwanSeminormal B) (q : Ideal A) [q.IsPrime]
    (hg : ∀ a ∈ q, ∀ b ∈ q, ∃ d ∈ q, d ∣ a ∧ d ∣ b)
    (hr : ∀ a ∈ q, ∀ n : ℕ, 0 < n → ∃ d ∈ q, d ^ n ∣ a) :
    IsReduced (q.Fiber B) := by
  let M := Algebra.algebraMapSubmonoid B q.primeCompl
  let T := Localization M
  have h : ((q.map j).map (algebraMap B T)).IsRadical := by
    have he := IsLocalization.map_radical M T (q.map j)
    rw [(radical_extension hs q hg hr).radical] at he
    exact he.ge
  have := (Ideal.isRadical_iff_quotient_reduced _).mp h
  let : Algebra B (q.Fiber B) := Algebra.TensorProduct.rightAlgebra
  let e := Ideal.Fiber.algEquivAux₁ (S := B) q
  exact isReduced_of_injective e e.injective

end ScottishTwenty.Ordinary
end
