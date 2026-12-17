module
public import LocalPerfectoid.Questions.Q15.Gauss
public import LocalPerfectoid.Questions.Q15.CommonMultiples
public import LocalPerfectoid.Questions.Q15.RealCriterion

/-! # Witt coherence forces the norm group to contain every positive real -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open Function TauCeti WittVector
open scoped NormedField Valued

variable (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [Algebra V K] [IsFractionRing V K]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v, algebraMap V K v = x)

include hv in
theorem common_of_coherent [IsCoherentRing (WittVector p V)] : CommonMultiples V := by
  have hd := dvd_iff_norm _ (IsFractionRing.injective V K) hv
  have : ValuationRing V := ValuationRing.iff_dvd_total.mpr ⟨fun a b ↦ by
    rw [hd, hd]; exact le_total _ _⟩
  intro a b hb ha
  choose c hc using ha
  let g : WittVector p V := WittVector.mk p (fun n ↦ c n ^ (p ^ n))
  have hg (n) : g.teichmullerCoeff n = c n := teichmullerCoeff_eq_iff.mpr rfl
  obtain ⟨Q, hQ⟩ := principal_colon (f := teichmuller p b) (show constantCoeff _ ≠ 0 from hb) g
  have hz := (hQ Q).mpr dvd_rfl
  have haQ (n) : a n ∣ constantCoeff Q := by
    have he : b ∣ c n * constantCoeff Q := by
      rw [hd, map_mul, norm_mul, ← hg]
      exact gauss_le p V K hv b g Q hz n
    have hn : c n ≠ 0 := fun hh ↦ hb (by rw [hc n, hh, mul_zero])
    rw [hc n, mul_comm (a n), mul_dvd_mul_iff_left hn] at he
    exact he
  refine ⟨constantCoeff Q, fun v ↦ ⟨fun h ↦ ?_, fun h n ↦ (haQ n).trans h⟩⟩
  have hh : teichmuller p b ∣ g * teichmuller p v := by
    rw [mul_comm, teichmuller_dvd_iff]
    intro n
    rw [teichmullerCoeff_teichmuller_mul, hg, hc n]
    exact mul_dvd_mul_right (h n) _
  exact map_dvd constantCoeff ((hQ _).mp hh)

include hv in
theorem full_of_coherent [IsCoherentRing (WittVector p V)] :
    ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r := by
  let i : V →+* Valued.integer K :=
    (algebraMap V K).codRestrict (Valued.integer K) fun a ↦
      Valued.integer.mem_iff_norm_le_one.mpr ((hv _).mpr ⟨a, rfl⟩)
  have hi : Injective i := fun a b h ↦ IsFractionRing.injective V K (congrArg Subtype.val h)
  have hs : Surjective i := by
    intro x
    obtain ⟨v, hv'⟩ := (hv x).mp (Valued.integer.mem_iff_norm_le_one.mp x.property)
    exact ⟨v, Subtype.ext hv'⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (algebraMap V K), CharP.cast_eq_zero V p, map_zero])
  have : PerfectRing K p := by
    refine ⟨frobenius_inj K p, fun z ↦ ?_⟩
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective V z
    obtain ⟨u, hu⟩ := (PerfectRing.bijective_frobenius (R := V) (p := p)).2 x
    obtain ⟨v, hv'⟩ := (PerfectRing.bijective_frobenius (R := V) (p := p)).2 y
    refine ⟨algebraMap V K u / algebraMap V K v, ?_⟩
    dsimp only at hu hv' ⊢
    rw [div_pow, ← map_pow, ← map_pow, hu, hv']
  have h := (common_of_coherent p V K hv).transfer (RingEquiv.ofBijective i ⟨hi, hs⟩)
  exact full_of_intersections (dense_norm_perfect K p) h.intersections

end ScottishFifteen
end
