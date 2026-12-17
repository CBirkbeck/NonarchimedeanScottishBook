module

public import LocalPerfectoid.Questions.Q25.DigitDivision

/-! # A coordinate test at finite depth for an arbitrary strict presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Digits

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "R" => powerBoundedSubring A
local notation "T" => powerBoundedSubring (Disc.Tate I K)
local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "ι" => RingHom.comp (φ) (Disc.constant (I := I) (K := K))
local notation "σ" => f.powerBoundedMap hA hA

theorem val (c : 𝒪[K]) : ((ι) c : A) = algebraMap K A c.val := by
  simp only [RingHom.comp_apply, AlgHom.coe_powerBoundedMap, Disc.constant_coe, AlgHom.commutes]

omit [CompleteSpace K] hp [IsPerfectoidField p K] in
theorem scalar_div {d : 𝒪[K]} (h : ‖(p : K)‖ ≤ ‖(d : K)‖) : d ∣ (p : 𝒪[K]) := by
  have hr : powerBoundedSubringEquivInteger.symm d ∣ (p : powerBoundedSubring K) := by
    rw [powerBoundedSubring.dvd_iff_norm_le, Subring.coe_natCast,
      coe_powerBoundedSubringEquivInteger_symm]
    exact h
  simpa only [map_natCast,
    RingEquiv.apply_symm_apply] using map_dvd powerBoundedSubringEquivInteger hr

theorem scalar_roots {d : 𝒪[K]} (hd : d ∣ (p : 𝒪[K])) (a : 𝒪[K]) :
    ∃ y, d ∣ a - y ^ p := by
  obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
    (powerBoundedSubringEquivInteger.symm a)
  refine ⟨powerBoundedSubringEquivInteger y, hd.trans ?_⟩
  simpa only [map_natCast, map_sub, map_pow, RingEquiv.apply_symm_apply] using
    map_dvd powerBoundedSubringEquivInteger hy

/-- All integral elements have representatives with this denominator,
up to an error absorbed by the test. -/
def Bound (N : ℕ) (d : 𝒪[K]) : Prop :=
  ∀ x : R, ∃ y : T, ((ι) d) ^ (N + 1) ∣ ((ι) d) ^ N * x - (φ) y

include hf in
/-- An exact finite coordinate test at any admissible depth. Neither
a distinguished presentation nor reducedness of the affinoid is required. -/
theorem criterion (N : ℕ) (t d : 𝒪[K]) (ht : t ^ (p ^ (N + 1)) = d)
    (hd : 0 < ‖(d : K)‖) (hd' : ‖(d : K)‖ < 1) (hp' : ‖(p : K)‖ ≤ ‖(d : K)‖)
    (hb : Bound hA π N d) :
    (AffinoidLimit f.toRingHom p ↔
      ∃ m : ℕ, ∀ i : I, Digits p ((ι) d) (N + 1)
        ((σ ^ m) ((φ) (Disc.coord (K := K) i)))) ∧
    (∀ m : ℕ, (∀ i : I, Digits p ((ι) d) (N + 1) ((σ ^ m) ((φ) (Disc.coord (K := K) i)))) →
      ∀ x, ∃ y, (ι) d ∣ (σ ^ m) x - y ^ p) := by
  let := IsTateRing.of_normedAlgebra K A
  have hdiv := scalar_div p hp'
  have hσ (a : 𝒪[K]) : σ ((ι) a) = (ι) a :=
    Subtype.ext (by rw [AlgHom.coe_powerBoundedMap, val, f.commutes])
  have hu (e : 𝒪[K]) (he : e ∣ d) : IsUnit ((ι) e : A) := by
    have hd0 : d ≠ 0 := fun h ↦ (norm_pos_iff.mp hd) (by rw [h, Subring.coe_zero])
    have he0 : (e : K) ≠ 0 := fun h ↦ (ne_zero_of_dvd_ne_zero hd0 he)
      (Subtype.ext h)
    rw [val]
    exact (isUnit_iff_ne_zero.mpr he0).map _
  have hr (e : 𝒪[K]) (he : e ∣ d) : IsLeftRegular ((ι) e) :=
    fun _ _ h ↦ Subtype.ext ((hu e he).mul_left_cancel (congrArg Subtype.val h))
  have hpow (e : 𝒪[K]) (he : e ∣ d) (a : R) : ((ι) e) ^ p ∣ a ^ p → (ι) e ∣ a :=
    (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero
      (show IsUnit (algebraMap R A ((ι) e)) from hu e he)).mp
  have hpos : 0 < ‖((d ^ (N + 1) : 𝒪[K]) : K)‖ := by
    rw [Subring.coe_pow, norm_pow]
    exact pow_pos hd _
  let w := (ι) (t ^ (p ^ N))
  have hw : w ^ p = (ι) d := by rw [← ht, pow_succ, pow_mul, map_pow]
  have hw' : IsPseudoUniformizer (w : A) := by
    have hx : ((w : A) ^ p) = algebraMap K A (d : K) := by rw [← Subring.coe_pow, hw, val]
    have hnil : IsTopologicallyNilpotent ((w : A) ^ p) := by
      rw [hx]
      exact ((isPseudoUniformizer_iff_norm_lt_one.mpr
        ⟨norm_pos_iff.mp hd, hd'⟩).map (continuous_algebraMap K A)).isTopologicallyNilpotent
    exact isPseudoUniformizer_iff.mpr
      ⟨hu _ (by rw [← ht, pow_succ, pow_mul]; exact dvd_pow_self _ hp.out.ne_zero),
        (isTopologicallyNilpotent_pow_iff hp.out.ne_zero).mp hnil⟩
  have hwf : f (w : A) = w := (f.coe_powerBoundedMap hA hA w).symm.trans
    (congrArg Subtype.val (hσ _))
  have hpd : w ^ p ∣ (p : R) := by rw [hw, ← map_natCast (ι)]; exact map_dvd _ hdiv
  rw [affinoid_iff_precision hA f hf p w hw' hwf hpd, hw]
  exact ⟨finite_test p (ι) d (scalar_roots p hdiv) hdiv hr hpow
      Disc.constant (φ) σ (fun _ ↦ rfl) hσ Disc.coord N t ht (Disc.generate _ hpos) hb,
    fixed p (ι) d (scalar_roots p hdiv) hdiv hr hpow
      Disc.constant (φ) σ (fun _ ↦ rfl) hσ Disc.coord N t ht (Disc.generate _ hpos) hb⟩

end ScottishTwentyFive.Eventual.Digits
end
