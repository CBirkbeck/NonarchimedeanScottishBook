module

public import LocalPerfectoid.Questions.Q02.RootObstruction
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# The complete uniform Tate equaliser and its integral Frobenius

The topology is the induced product topology. We prove completeness and
uniformity for the subring itself, and use the integral Frobenius theorem
for Tau Ceti's perfectoid Tate rings to pass from a missing root to
nonperfectoidness.
-/

@[expose] public section

open TauCeti.Huber TauCeti.Perfectoid
namespace ScottishBook.Question02.Carry

variable {B C D : Type*} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  {f : B →+* D} {g : C →+* D} {p : ℕ}

theorem closed_equaliser (hf : Continuous f) (hg : Continuous g) :
    IsClosed (equaliser f g : Set (B × C)) :=
  isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)

theorem complete_equaliser [CompleteSpace B] [CompleteSpace C]
    (hf : Continuous f) (hg : Continuous g) : CompleteSpace (equaliser f g) :=
  (closed_equaliser hf hg).completeSpace_coe

theorem unit_equaliser (f : B →+* D) (g : C →+* D)
    (hb : IsUnit (p : B)) (hc : IsUnit (p : C)) : IsUnit (p : equaliser f g) := by
  let b := (↑(hb.unit⁻¹) : B)
  let c := (↑(hc.unit⁻¹) : C)
  have hb' : (p : B) * b = 1 := hb.unit.mul_inv
  have hc' : (p : C) * c = 1 := hc.unit.mul_inv
  have he : (b, c) ∈ equaliser f g := by
    apply mem_equaliser.mpr
    apply (hb.map f).mul_right_inj.mp
    change f (p : B) * f b = f (p : B) * g c
    rw [← map_mul, hb', map_one, map_natCast, ← map_natCast g, ← map_mul, hc', map_one]
  apply IsUnit.of_mul_eq_one (⟨(b, c), he⟩ : equaliser f g)
  apply Subtype.ext
  exact Prod.ext hb' hc'

theorem norm_p_equaliser (f : B →+* D) (g : C →+* D)
    (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1) : ‖(p : equaliser f g)‖ < 1 :=
  max_lt hb hc

theorem pow_equaliser (f : B →+* D) (g : C →+* D)
    (hb : IsPowMul (norm : B → ℝ)) (hc : IsPowMul (norm : C → ℝ)) :
    IsPowMul (norm : equaliser f g → ℝ) := by
  intro x n hn
  change max ‖x.val.1 ^ n‖ ‖x.val.2 ^ n‖ = (max ‖x.val.1‖ ‖x.val.2‖) ^ n
  rw [hb _ hn, hc _ hn, max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem tate_equaliser [IsUltrametricDist B] [IsUltrametricDist C]
    (f : B →+* D) (g : C →+* D) (hub : IsUnit (p : B)) (huc : IsUnit (p : C))
    (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1) : IsTateRing (equaliser f g) := by
  let := ultra_prod (B := B) (C := C)
  exact IsTateRing.of_isUnit_norm_lt_one (unit_equaliser f g hub huc)
    (norm_p_equaliser f g hb hc)

theorem uniform_equaliser (f : B →+* D) (g : C →+* D)
    (hub : IsUnit (p : B)) (huc : IsUnit (p : C)) (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ)) :
    IsUniform (equaliser f g) :=
  IsUniform.of_isPowMul (IsPseudoUniformizer.of_norm_lt_one
    (unit_equaliser f g hub huc) (norm_p_equaliser f g hb hc)) (pow_equaliser f g hB hC)

/-- The missing root is tested only on the second projection. -/
theorem not_perfectoid_of_no_root [Fact p.Prime] [IsTateRing (equaliser f g)]
    [CompleteSpace (equaliser f g)]
    (hub : IsUnit (p : B)) (huc : IsUnit (p : C)) (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    (h : ∃ a : B × C, a ∈ equaliser f g ∧ ‖a‖ ≤ 1 ∧
      ∀ y : B × C, y ∈ equaliser f g → ‖y‖ ≤ 1 → ¬ ‖a.2 - y.2 ^ p‖ < 1) :
    ¬ IsPerfectoidTateRing p (equaliser f g) := by
  intro hperf
  obtain ⟨a, ha, han, bad⟩ := h
  let A := equaliser f g
  let S := powerBoundedSubring A
  have hp := IsPseudoUniformizer.of_norm_lt_one (unit_equaliser f g hub huc)
    (norm_p_equaliser f g hb hc)
  have H (y : S) : ‖y.val.val‖ ≤ 1 :=
    (hp.isPowerBounded_iff_norm_le_one (pow_equaliser f g hB hC)).mp
      (mem_powerBoundedSubring.mp y.property)
  let a' : A := ⟨a, ha⟩
  have ha' : a' ∈ S := mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one han)
  obtain ⟨y, d, he⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
    (⟨a', ha'⟩ : S)
  apply bad y.val.val y.val.property (H y)
  let e : S →+* C := (RingHom.snd B C).comp (A.subtype.comp S.subtype)
  have h' := congrArg e he
  rw [map_sub, map_pow, map_mul, map_natCast] at h'
  change a.2 - y.val.val.2 ^ p = (p : C) * d.val.val.2 at h'
  rw [h']
  exact (norm_mul_le _ _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_snd_le _).trans (H d))).trans_lt hc)

end ScottishBook.Question02.Carry
end
