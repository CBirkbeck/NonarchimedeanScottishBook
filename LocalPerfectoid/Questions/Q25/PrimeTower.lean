module

public import LocalPerfectoid.Questions.Q25.KummerStep

/-! # Normal series of prime-power Galois extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

private theorem normal_subgroup_of_card_succ {G : Type} [Group G] [Finite G]
    {p n : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ (n + 1)) :
    ∃ H : Subgroup G, H.Normal ∧ H.index = p ∧ Nat.card H = p ^ n := by
  have hp : p.Prime := Fact.out
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p
    (show p ^ n ∣ Nat.card G by rw [h, pow_succ]; exact dvd_mul_right _ _)
  have hi := H.card_mul_index
  rw [hH, h, pow_succ] at hi
  replace hi := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) hi
  refine ⟨H, Subgroup.normal_of_index_eq_minFac_card ?_, hi, hH⟩
  rw [hi, h]
  have hq := Nat.minFac_prime (show p ^ (n + 1) ≠ 1 from
    (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero n)).ne')
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm

variable {E L : Type} [NontriviallyNormedField E] [NontriviallyNormedField L]
    [NormedAlgebra E L]

@[instance_reducible] private def intermediateNorm
    (K : IntermediateField E L) : NontriviallyNormedField K :=
  { (inferInstance : NormedField K) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := E)
      exact ⟨algebraMap E K x, hx.trans_eq (norm_algebraMap' K x).symm⟩ }

attribute [local instance] intermediateNorm

@[instance_reducible] private def intermediateTop (K : IntermediateField E L) : NormedAlgebra K L :=
  { (inferInstance : Algebra K L) with
    norm_smul_le x y := by rw [Algebra.smul_def, norm_mul]; exact le_rfl }

attribute [local instance] intermediateTop

variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] [NormedAlgebra F L]
    [IsScalarTower F E L]

@[instance_reducible] private def intermediateBottom
    (K : IntermediateField E L) : NormedAlgebra F K :=
  { (inferInstance : Algebra F K) with
    norm_smul_le x y := norm_smul_le x (y : L) }

private theorem intermediate_tower (K : IntermediateField E L) :
    IsScalarTower F K L :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

variable [IsUltrametricDist F] [CompleteSpace F]
    [IsUltrametricDist E] [CompleteSpace E]
    [IsUltrametricDist L]
    [FiniteDimensional F L] [FiniteDimensional E L] [FiniteDimensional F E]
    {p : ℕ} [Fact p.Prime]

omit [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F L] in
theorem KummerStep.of_prime_power (H : KummerStep F p)
    (hp : ‖(p : F)‖ < 1) (hζ : ∃ ζ : F, IsPrimitiveRoot ζ p)
    (hs : ∀ x : L, ∃ a : F, ‖a‖ = ‖x‖)
    [IsGalois E L] (he : UnitBasis F E) {n : ℕ} (hn : finrank E L = p ^ n) :
    UnitBasis F L := by
  induction n generalizing E with
  | zero =>
    apply he.trans
    apply unitBasis_of_degree_unit
    · simp [hn]
    intro x
    obtain ⟨a, ha⟩ := hs x
    exact ⟨_, (norm_algebraMap' E a).trans ha⟩
  | succ n ih =>
    obtain ⟨N, hN, hi, hc⟩ :=
      normal_subgroup_of_card_succ ((IsGalois.card_aut_eq_finrank E L).trans hn)
    let K := fixedField N
    let _ := intermediateBottom (F := F) K
    have := intermediate_tower (F := F) K
    have := ultra_extension E K
    have := FiniteDimensional.completeSpace E K
    have := FiniteDimensional.trans F E K
    have h₁ : finrank E K = p := by
      rw [finrank_eq_fixingSubgroup_index L, show K = fixedField N from rfl,
        fixingSubgroup_fixedField, hi]
    have h₂ : finrank K L = p ^ n := (finrank_fixedField_eq_card N).trans hc
    have hs' (x : K) : ∃ a : F, ‖a‖ = ‖x‖ := hs (x : L)
    exact ih (E := K) (H.of_galois hp h₁ hs' hζ he) h₂

theorem KummerStep.of_finite_galois [IsGalois F L] (H : KummerStep F p)
    (hp : ‖(p : F)‖ < 1) (hζ : ∃ ζ : F, IsPrimitiveRoot ζ p)
    (hs : ∀ x : L, ∃ a : F, ‖a‖ = ‖x‖) : UnitBasis F L := by
  let P : Sylow p Gal(L / F) := Classical.choice inferInstance
  let K := fixedField P.toSubgroup
  have := ultra_extension F K
  have := FiniteDimensional.completeSpace F K
  have hi : finrank F K = P.toSubgroup.index := by
    rw [finrank_eq_fixingSubgroup_index L, show K = fixedField P.toSubgroup from rfl,
      fixingSubgroup_fixedField]
  have h₁ : UnitBasis F K := by
    apply unitBasis_of_degree_unit
    · rw [hi]
      exact norm_natCast_eq_one_of_coprime hp ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        P.not_dvd_index)
    exact fun x ↦ hs (x : L)
  obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
  exact H.of_prime_power hp hζ hs h₁ ((finrank_fixedField_eq_card P.toSubgroup).trans hn)

end ScottishTwentyFive.Eventual.Stable
end
