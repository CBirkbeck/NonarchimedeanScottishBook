module

public import LocalPerfectoid.Questions.Q15.ContradictionDigit

/-! # The weighted factors contradict principality of the colon ideal -/

@[expose] public section
namespace ScottishFifteen.Obstruction
open WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (D : Obstruction p V)
local notation "R" => WittVector p V
local notation "ξ" => fun i : ℕ ↦ teichmuller p (D.a i) - (p : R)

private lemma common_factor {S : Type} [CommRing S] [IsDomain S] {f g Q H : S}
    (hne : f ≠ 0) (hQ : ∀ x, f ∣ g * x ↔ Q ∣ x) (hH : f = Q * H)
    {P : S} (hf : P ∣ f) (hg : P ∣ g) : P ∣ H := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hw⟩ := (hQ u).mp (show f ∣ g * u from
    ⟨v, by rw [hu, hv, mul_assoc, mul_assoc, mul_comm v u]⟩)
  refine ⟨w, mul_left_cancel₀ (show Q ≠ 0 from fun h ↦ hne (by rw [hH, h, zero_mul])) ?_⟩
  rw [← hH, hu, hw, mul_left_comm]

omit [IsDomain V] [PerfectRing V p] in
private lemma nonzero_factor (i : ℕ) : ξ i ≠ 0 := by
  intro h
  exact D.a_ne i ((D.digit_factor i).symm.trans ((congrArg constantCoeff h).trans (map_zero _)))

/-- The two witnesses cannot have a principal colon ideal. -/
theorem impossible (f g Q : R) (hf : constantCoeff f = D.b)
    (hQ : ∀ x, f ∣ g * x ↔ Q ∣ x)
    (hfd : ∀ n : ℕ, (∏ i ∈ range n, (ξ i) ^ (p ^ (i + 1))) ∣ f)
    (hg : ∀ i, ∃ z : R, g = ξ i * z ∧ Regular (ξ i) z)
    (hreg : ∀ i j, i ≠ j → Regular (ξ i) (ξ j)) : False := by
  have hne : f ≠ 0 := fun h ↦ D.b_ne (by rw [← hf, h, map_zero])
  have hpow (i : ℕ) : p ^ (i + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  obtain ⟨H, hH⟩ := (hQ f).mp (dvd_mul_left _ _)
  have hPH (n : ℕ) : (∏ i ∈ range n, ξ i) ∣ H := by
    apply common_factor hne hQ hH
    · exact (prod_dvd_prod_of_dvd _ _
        (fun i _ ↦ dvd_pow_self (ξ i) (hpow i))).trans (hfd n)
    · exact Regular.prod_dvd _ hreg _ (fun i _ ↦ by
        obtain ⟨z, hz, _⟩ := hg i
        exact ⟨z, hz⟩)
  have hq (i : ℕ) : (ξ i) ^ (p ^ (i + 1) - 1) ∣ Q := by
    obtain ⟨z, hz, hr⟩ := hg i
    have hm : (ξ i) ^ (p ^ (i + 1)) ∣ g * Q :=
      (dvd_prod_of_mem (fun j ↦ (ξ j) ^ (p ^ (j + 1))) (mem_range.mpr (Nat.lt_succ_self i))).trans
        ((hfd _).trans ((hQ Q).mpr (dvd_refl _)))
    rw [hz, mul_assoc, ← pow_sub_one_mul (hpow i), mul_comm _ (ξ i),
      mul_dvd_mul_iff_left (D.nonzero_factor i)] at hm
    exact hr.pow_left (D.nonzero_factor i) _ _ hm
  have hQQ (n : ℕ) : (∏ i ∈ range n, (ξ i) ^ (p ^ (i + 1) - 1)) ∣ Q :=
    Regular.prod_dvd _ (fun i j hij ↦ ((hreg i j hij).pow_left
      (D.nonzero_factor i) _).pow_right _) _ (fun i _ ↦ hq i)
  have hbc : D.b ∣ constantCoeff Q * D.c := by
    apply (D.weighted _).mp
    intro n
    have hA := (D.lcm D.c).mpr (dvd_refl _) n
    have hq' := map_dvd constantCoeff (hQQ n)
    rw [map_prod] at hq'
    simp only [map_pow, digit_factor] at hq'
    have hprod := mul_dvd_mul hq' hA
    rw [← prod_mul_distrib] at hprod
    simpa only [pow_sub_one_mul (hpow _)] using hprod
  have he : constantCoeff Q * constantCoeff H = D.b := by rw [← map_mul, ← hH, hf]
  have hq0 : constantCoeff Q ≠ 0 := fun h ↦ D.b_ne (by rw [← he, h, zero_mul])
  rw [← he, mul_dvd_mul_iff_left hq0] at hbc
  obtain ⟨v, hv⟩ := hbc
  obtain ⟨z, hz⟩ := constantCoeff_surjective p v
  exact D.no_multiple (H * z) (by rw [map_mul, hz, hv]) (fun n ↦ dvd_mul_of_dvd_left (hPH n) _)

end ScottishFifteen.Obstruction
