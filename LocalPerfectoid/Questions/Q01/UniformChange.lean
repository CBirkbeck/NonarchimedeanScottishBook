module

public import LocalPerfectoid.Questions.Q01.UniformNormalize
public import LocalPerfectoid.Questions.Q01.UniformSup
public import LocalPerfectoid.Questions.Q01.UniformMetric
public import LocalPerfectoid.Questions.Q01.UniformProduct

@[expose] public section

/-! # Changing a power-multiplicative norm by normalizing its spectrum -/

namespace ScottishBookUniform
universe u
open TauCeti
variable {A : Type u} [Field A]

theorem attains (M : RingNorm A) (hm : IsPowMul M) (a : A) :
    ∃ α : MulRingSeminorm A, (∀ b, α b ≤ M b) ∧ α a = M a := by
  apply RingSeminorm.exists_mulRingSeminorm_le_and_apply_eq
    (ρ := M.toRingSeminorm) hm
  refine RingSeminorm.ne_zero_iff.mpr ⟨1, ?_⟩
  exact fun h => one_ne_zero (M.eq_zero_of_map_eq_zero' _ h)

theorem ultrametric_of_continuous (N M : RingNorm A) (hna : IsNonarchimedean N)
    (hm : IsPowMul M) (h : ∃ z : A, z ≠ 0 ∧ ∀ b, N b ≤ N z → M b < 1) :
    IsNonarchimedean M := by
  obtain ⟨z, hz, hz'⟩ := h
  intro a b
  obtain ⟨α, hα, he⟩ := attains M hm (a + b)
  let v : AbsoluteValue A ℝ :=
    { toFun := α
      map_mul' := map_mul α
      nonneg' := apply_nonneg α
      eq_zero' := fun _ ↦ map_eq_zero α
      add_le' := map_add_le_add α }
  have hna' : IsNonarchimedean v := by
    apply AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast.mpr
    refine ⟨(α z)⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    change α (n : A) ≤ (α z)⁻¹
    have hpos : 0 < α z := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm (mt (map_eq_zero α).mp hz))
    rw [← one_div, le_div_iff₀ hpos, ← map_mul]
    refine (hα _).trans (hz' _ ?_).le
    induction n with
    | zero => simp [apply_nonneg]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (hna _ _).trans (max_le ih le_rfl)
  rw [← he]
  exact (hna' a b).trans (max_le_max (hα a) (hα b))

private theorem small_ball (M B : RingNorm A) (z : A) (hz : z ≠ 0)
    (hb : B z < 1) (h : ∀ x, M x < 1 → B x < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ x, M x < δ → B x < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hb
  let w := z ^ (n+1)
  have hw : w ≠ 0 := pow_ne_zero _ hz
  have hb' : B w < ε := by
    have hu : B w ≤ B z ^ (n+1) :=
      map_pow_le_pow B z (Nat.succ_pos n).ne'
    exact hu.trans_lt ((pow_le_pow_of_le_one (apply_nonneg _ _) hb.le (Nat.le_succ n)).trans_lt hn)
  have hm : 0 < M w⁻¹ := lt_of_le_of_ne (apply_nonneg _ _)
    fun ht => inv_ne_zero hw (M.eq_zero_of_map_eq_zero' _ ht.symm)
  refine ⟨(M w⁻¹)⁻¹, inv_pos.mpr hm, fun x hx => ?_⟩
  rw [← one_div] at hx
  have hx' := h (x * w⁻¹) ((map_mul_le_mul M _ _).trans_lt
    ((lt_div_iff₀ hm).mp hx))
  calc
    B x = B (x * w⁻¹ * w) := by rw [inv_mul_cancel_right₀ hw]
    _ ≤ B (x * w⁻¹) * B w := map_mul_le_mul B _ _
    _ ≤ B w := mul_le_of_le_one_left (apply_nonneg _ _) hx'.le
    _ < ε := hb'

abbrev normTopology {A : Type*} [Ring A] (M : RingNorm A) :=
  M.toNormedRing.toUniformSpace.toTopologicalSpace

private theorem normalize (M : RingNorm A) (hm : IsPowMul M) (hna : IsNonarchimedean M)
    (z : A) (hz : z ≠ 0) (hz' : M z < 1) :
    ∃ (ι : Type u) (_ : Nonempty ι) (v : ι → MulRingSeminorm A) (B : RingNorm A),
      normTopology M = normTopology B ∧ (∀ i, IsNonarchimedean (v i)) ∧ (∀ i, v i z⁻¹ = 2) ∧
      (∀ a, IsGreatest (Set.range (fun i => v i a)) (B a)) := by
  let : NormedCommRing A := { M.toNormedRing, (inferInstance : CommRing A) with }
  have : IsUltrametricDist A := by
    constructor
    intro x y w
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have h := hna (x-y) (y-w)
    rw [sub_add_sub_cancel] at h
    exact h
  have hπ : ∀ α : Spectrum A, 1 < α z⁻¹ := by
    intro α
    rw [map_inv₀]
    have hpos : 0 < α z := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm (mt (map_eq_zero α).mp hz))
    exact (one_lt_inv₀ hpos).mpr ((α.apply_le_norm z).trans_lt hz')
  obtain ⟨v, hv, hvπ, hvc, hv1, _⟩ := exists_normalization (Field.toIsField A) z⁻¹ hπ
  obtain ⟨B, hB⟩ := exists_sup_norm v hvc
  have h₁ (a : A) (ha : M a < 1) : B a < 1 := by
    obtain ⟨i, hi⟩ := (hB a).1
    rw [← hi]
    exact (hv1 i a).mpr ((i.apply_le_norm a).trans_lt ha)
  have h₂ (a : A) (ha : B a < 1) : M a < 1 := by
    obtain ⟨α, hα, he⟩ := attains M hm a
    let i : Spectrum A := ⟨α, hα⟩
    rw [← he]
    exact (hv1 i a).mp (((hB a).2 (Set.mem_range_self i)).trans_lt ha)
  exact ⟨Spectrum A, inferInstance, v, B, (ringNorm_topology_eq_iff M B).mpr
    ⟨small_ball M B z hz (h₁ z hz') h₁, small_ball B M z hz hz' h₂⟩, hv, hvπ, hB⟩

/-- A common normalization is a multiplicative norm when its maximum metric
is complete. -/
theorem norm_exists (M : RingNorm A) (hm : IsPowMul M) (hna : IsNonarchimedean M)
    (hC : @CompleteSpace A M.toNormedRing.toUniformSpace)
    (z : A) (hz : z ≠ 0) (hz' : M z < 1) :
    ∃ B : RingNorm A, normTopology M = normTopology B ∧ IsNonarchimedean B ∧
      (∀ a b, B (a*b) = B a * B b) ∧ B z⁻¹ = 2 := by
  obtain ⟨ι, hi, v, B, htop, hv, hvπ, hB⟩ := normalize M hm hna z hz hz'
  let : NormedRing A := B.toNormedRing
  have : CompleteSpace A := ringNorm_complete M B htop hC
  have hd (a b : A) : IsGreatest (Set.range (fun i => v i (a - b))) (dist a b) := by
    rw [dist_eq_norm]
    exact hB (a-b)
  obtain ⟨i⟩ := hi
  have he (a : A) : B a = v i a := by
    obtain ⟨j, hj⟩ := (hB a).1
    exact hj.symm.trans (rigidity v hv hd z⁻¹ hvπ j i a)
  refine ⟨B, htop, ?_, ?_, (he _).trans (hvπ i)⟩
  · intro a b
    rw [he, he, he]
    exact hv i a b
  · intro a b
    rw [he, he, he, map_mul]

end ScottishBookUniform
