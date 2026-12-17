module

public import LocalPerfectoid.Questions.Q25.DigitCriterion
public import TauCeti.RingTheory.Affinoid.QuotientNorm
public import TauCeti.RingTheory.Affinoid.FunctionAlgebra

/-! # Choosing the depth independently of the endomorphism -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Digits

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (hπ : Surjective π)

local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "ι" => RingHom.comp (φ) (Disc.constant (I := I) (K := K))
local notation "T" => Disc.Tate I K
local notation "B" => A ⧸ nilradical A

include hπ in
/-- Open mapping on the reduced quotient supplies a uniform denominator.
Nilpotent errors are divisible by every scalar power in the integral ring. -/
theorem bound (ρ : ℝ) (hρ : ρ < 1) :
    ∃ N : ℕ, ∀ d : 𝒪[K], 0 < ‖(d : K)‖ → ‖(d : K)‖ ≤ ρ → Bound hA π N d := by
  let := hA.isClosed_ideal (nilradical A)
  let hB := hA.quotient (nilradical A)
  let q := Ideal.Quotient.mkₐ K (nilradical A)
  have := (isAffinoidAlgebra_tate (K := K) (σ := I)).isNoetherianRing
  have hopen := (hB.isOpenQuotientMap (q.comp π)
    ((Ideal.Quotient.mkₐ_surjective K (nilradical A)).comp hπ)).isOpenMap
  have ho : q.comp π '' {y : T | ‖y‖ < 1} ∈ 𝓝 (0 : B) :=
    (hopen _ (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨0, by simp, map_zero _⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp ho
  have : IsReduced (A ⧸ nilradical A) := by
    constructor
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨m, hm⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hm
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    obtain ⟨l, hl⟩ := hm
    exact ⟨m * l, by rw [pow_mul, hl]⟩
  obtain ⟨C, hC, hc⟩ := hB.exists_norm_le_mul_supSeminorm
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hρ
  refine ⟨N, fun d hd hd' x ↦ ?_⟩
  let u := (ι) d
  let z := u ^ N * x
  have hu : (u : A) = algebraMap K A (d : K) := val hA π d
  have hz : supSeminorm K (z : A) ≤ ‖(d : K)‖ ^ N := by
    unfold z
    rw [Subring.coe_mul, Subring.coe_pow, hu, ← map_pow, ← Algebra.smul_def,
      supSeminorm_smul, norm_pow]
    exact mul_le_of_le_one_right (pow_pos hd N).le
      (hA.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp x.property))
  have hh : q (z : A) ∈ Metric.ball (0 : B) ε := by
    rw [mem_ball_zero_iff]
    refine (hc _).trans_lt ?_
    rw [show q (z : A) = Ideal.Quotient.mk _ (z : A) from rfl, supSeminorm_mk_nilradical, mul_comm]
    exact (lt_div_iff₀ hC).mp
      ((hz.trans (pow_le_pow_left₀ hd.le hd' N)).trans_lt hN)
  obtain ⟨y, hy, he⟩ := hb hh
  let Y : powerBoundedSubring T := ⟨y,
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hy.le)⟩
  have he' : q (π y) = q (z : A) := he
  have hpos : 0 < ‖(d : K) ^ (N + 1)‖ := by rw [norm_pow]; exact pow_pos hd _
  refine ⟨Y, Affinoid.divides hA _ hpos _ ?_ _ ?_⟩
  · change (↑(u ^ (N + 1)) : A) = _
    rw [Subring.coe_pow, hu, map_pow]
  · apply le_trans _ hpos.le
    apply le_of_eq
    rw [hA.supSeminorm_eq_zero_iff, ← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem]
    change q ((z : A) - ((φ) Y : A)) = 0
    rw [AlgHom.coe_powerBoundedMap, map_sub]
    exact sub_eq_zero.mpr he'.symm

variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

/-- Approximate scalar roots give exact roots of the absolute value
strictly between the absolute value of p and one. -/
theorem scale (a : K) (ha : ‖(p : K)‖ < ‖a‖) (ha' : ‖a‖ < 1) (n : ℕ) :
    ∃ t : 𝒪[K], ‖((t ^ (p ^ n) : 𝒪[K]) : K)‖ = ‖a‖ := by
  induction n with
  | zero =>
    exact ⟨⟨a, Valued.integer.mem_iff_norm_le_one.mpr ha'.le⟩, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    have hle : ‖(t : K)‖ ≤ 1 := Valued.integer.mem_iff_norm_le_one.mp t.property
    have hpt : ‖(p : K)‖ < ‖(t : K)‖ := by
      rw [← ht, Subring.coe_pow, norm_pow] at ha
      apply ha.trans_le
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg (t : K)) hle
        (show 1 ≤ p ^ n from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))
    obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
      (powerBoundedSubringEquivInteger.symm t)
    let s := powerBoundedSubringEquivInteger y
    have hlt : ‖(t : K) + - (s : K) ^ p‖ < max ‖(t : K)‖ ‖- (s : K) ^ p‖ := by
      refine lt_max_of_lt_left (lt_of_le_of_lt ?_ hpt)
      simpa only [s, coe_powerBoundedSubringEquivInteger, coe_powerBoundedSubringEquivInteger_symm,
        Subring.coe_natCast, Subring.coe_pow, Subring.coe_add, Subring.coe_neg,
        sub_eq_add_neg] using
        powerBoundedSubring.dvd_iff_norm_le.mp hy
    have hs := IsUltrametricDist.norm_eq_of_add_norm_lt_max hlt
    rw [norm_neg] at hs
    refine ⟨s, ?_⟩
    rw [Subring.coe_pow, pow_succ', pow_mul, norm_pow, ← hs, ← norm_pow, ← Subring.coe_pow, ht]

include hπ in
/-- The scalar and recursion depth are chosen before the self-map. -/
theorem parameters :
    ∃ (N : ℕ) (t d : 𝒪[K]), t ^ (p ^ (N + 1)) = d ∧ 0 < ‖(d : K)‖ ∧ ‖(d : K)‖ < 1 ∧
      ‖(p : K)‖ < ‖(d : K)‖ ∧ Bound hA π N d := by
  obtain ⟨a, ha, hb, hc⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
    (IsPerfectoidField.norm_natCast_lt_one p K) 1
  rw [pow_one] at hc
  obtain ⟨N, hN⟩ := bound hA π hπ _ hb
  obtain ⟨t, ht⟩ := scale p a hc hb (N + 1)
  exact ⟨N, t, _, rfl, ht.symm ▸ ha, ht.trans_lt hb, hc.trans_eq ht.symm,
    hN _ (ha.trans_eq ht.symm) ht.le⟩

end ScottishTwentyFive.Eventual.Digits
end
