module

public import LocalPerfectoid.Shared.TameModel
public import TauCeti.Topology.Algebra.Valued.Integer

@[expose] public section

/-!
# Problem 26. A complete algebraically closed field with independent residues

Let F be the fraction field of the two-variable polynomial algebra over
the prime field. The Laurent series field F((t)) has all constants in its
valuation ring. They stay integral in its completed algebraic closure, so
reduction gives a homomorphism of fields from F into the residue field.
-/

namespace ScottishTwentySix

open scoped RatFunc NNReal WithZero NormedField Valued
open MonoidWithZeroHom.ValueGroup₀ UniformSpace

private theorem residue_map {K F : Type} [Field F] [NontriviallyNormedField K]
    [IsUltrametricDist K] (j : F →+* K) (hj : ∀ x, ‖j x‖ ≤ 1) : Nonempty (F →+* 𝓀[K]) :=
  ⟨(IsLocalRing.residue 𝒪[K]).comp (j.codRestrict 𝒪[K]
    fun x ↦ Valued.integer.mem_iff_norm_le_one.mpr (hj x))⟩

private theorem coefficient_field (F : Type) [Field F] [CharP F 2] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharP K 2) (_ : IsAlgClosed K), Nonempty (F →+* 𝓀[K]) := by
  let B := LaurentSeries F
  let t : B := algebraMap (RatFunc F) B RatFunc.X
  have ht : Valued.v t = WithZero.exp (-1 : ℤ) := by
    rw [show t = algebraMap (RatFunc F) (LaurentSeries F) RatFunc.X from rfl,
      RatFunc.coe_X, LaurentSeries.valuation_single_zpow]
  let : Valuation.RankOne (Valued.v (R := B)) :=
    { hom' := (WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)).comp embedding
      strictMono' := (WithZeroMulInt.toNNReal_strictMono
        (show (1 : ℝ≥0) < 2 by norm_num)).comp embedding_strictMono
      exists_val_nontrivial := ⟨t,by rw [ht]; exact WithZero.exp_ne_zero,by
        rw [ht,← WithZero.exp_zero]
        exact fun h ↦ (show (-1 : ℤ) ≠ 0 by decide) (WithZero.exp_injective h)⟩ }
  let : NontriviallyNormedField B := Valued.toNontriviallyNormedField _ ℤᵐ⁰
  have : IsUltrametricDist B :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (Valued.isNonarchimedean_norm _ ℤᵐ⁰)
  let E := AlgebraicClosure B
  let : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField B E
  let : NormedAlgebra B E := spectralNorm.normedAlgebra B E
  have : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra B
  let K := Completion E
  let : NontriviallyNormedField K := .mk (by
    obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm E
    exact ⟨(x : K),by rwa [Completion.norm_coe]⟩)
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra E
  have : IsAlgClosed K := ScottishBookTame.isAlgClosed_of_denseRange
    (F := E) (L := K) Completion.denseRange_coe
  let c : F →+* B := (HahnSeries.ofPowerSeries ℤ F).comp PowerSeries.C
  let j : F →+* K := (algebraMap E K).comp ((algebraMap B E).comp c)
  have : CharP K 2 := charP_of_injective_ringHom j.injective 2
  have hj (x : F) : ‖j x‖ ≤ 1 := by
    rw [RingHom.comp_apply, RingHom.comp_apply,
      norm_algebraMap', norm_algebraMap', Valued.toNormedField.norm_le_one_iff]
    exact (LaurentSeries.val_le_one_iff_eq_coe F _).mpr ⟨PowerSeries.C x,rfl⟩
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,residue_map j hj⟩

/-- A complete algebraically closed field of characteristic two with two
algebraically independent residue classes. -/
theorem exists_field :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharP K 2) (_ : IsAlgClosed K)
      (f : MvPolynomial Bool (ZMod 2) →+* 𝓀[K]), Function.Injective f := by
  let R := MvPolynomial Bool (ZMod 2)
  let F := FractionRing R
  obtain ⟨K,_,_,_,_,_,⟨g⟩⟩ := coefficient_field F
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    g.comp (algebraMap R F),g.injective.comp (IsFractionRing.injective R F)⟩

end ScottishTwentySix
