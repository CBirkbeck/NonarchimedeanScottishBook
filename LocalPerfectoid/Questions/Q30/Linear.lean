module
public import LocalPerfectoid.Questions.Q30.Thick
public import LocalPerfectoid.Questions.Q30.Countable
public import LocalPerfectoid.Questions.Q30.LocalEval

/-! # Simultaneous first-order information at a graph point -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph
open Filter Topology TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open IsLocalRing Cardinal Ambient

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R] {G : Tests R}
variable [IsTateRing (RingOf G)] {Ap : Subring (RingOf G)}
    (H : Inputs G K) (P : PairOfDefinition (RingOf G)) (hP : P.ringOfDefinition ≤ Ap)
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)

def Inputs.scalarEvaluator : Evaluator
    (point hAp H.coordinates.ρ H.coordinates.continuous_scalar) K where
  f := H.coordinates.ρ
  cont := H.coordinates.continuous_scalar
  unit a ha := isUnit_iff_ne_zero.mpr (point_ne hAp _ H.coordinates.continuous_scalar a ha)
  bounded := by
    intro t s hs h
    apply IsPowerBounded.of_norm_le_one
    have hle := (point_le hAp _ H.coordinates.continuous_scalar t s).mp h
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_
    rw [← norm_mul]
    rw [(show IsUnit (H.coordinates.ρ s) from isUnit_iff_ne_zero.mpr
      (point_ne hAp _ H.coordinates.continuous_scalar s hs)).mul_val_inv, norm_one]

variable (p : ℕ) [Fact p.Prime] [CharP K p]
omit [NormOneClass R] in
include p in
theorem Inputs.scalar_projection
    (i : Chart P (point hAp H.coordinates.ρ H.coordinates.continuous_scalar))
    (a : Section i.val.pres) :
    base ((H.evaluator hAp p).onSection i a) = (H.scalarEvaluator hAp).onSection i a := by
  let t := i.val.pres
  let _ := P.locUniformSpace t.num t.den _ t.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace t.num t.den _ t.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace t.num t.den _ t.hasDenominatorPower
  have he := ((H.evaluator hAp p).extend_unique t i.property).choose_spec.1
  have heq : base.comp ((H.evaluator hAp p).onChart t i.property) =
      (H.scalarEvaluator hAp).onChart t i.property := by
    apply ((H.scalarEvaluator hAp).extend_unique t i.property).choose_spec.2
    refine ⟨(show Continuous (base (K := K)) from continuous_coeff ∅).comp he.1, ?_⟩
    rw [RingHom.comp_assoc]
    exact congrArg (base.comp) he.2
  exact DFunLike.congr_fun heq (t.completionLocObjCommRingCatIso.hom.hom a)

include p hP in
theorem Inputs.large_stalk
    [IsLocalRing (Stalk P (point hAp H.coordinates.ρ H.coordinates.continuous_scalar))] :
    let S := Stalk P (point hAp H.coordinates.ρ H.coordinates.continuous_scalar)
    ¬IsNilpotent (maximalIdeal S) ∧ ℵ₀ ≤ Module.rank (ResidueField S) (CotangentSpace S) := by
  obtain ⟨f, z, hf, hz, hd⟩ := H.germs hAp p P
  refine ⟨Ambient.products f z hz hd, ?_⟩
  have : IsLocalHom (base.comp f) := by
    apply Evaluator.isLocalHom P hP hAp _ H.coordinates.continuous_scalar
      (H.scalarEvaluator hAp) rfl
    intro i a
    rw [RingHom.comp_apply, hf]
    exact H.scalar_projection P hAp p i a
  refine aleph0_le_cotangentRank (base.comp f) (fun i ↦ (linear i).comp f.toAddMonoidHom)
    ?_ z ?_ hz ?_
  · intro i x y
    change linear i (f (x * y)) = _
    rw [map_mul]
    exact linear_mul i _ _
  · intro x
    rw [← not_iff_not, ← ne_eq, ← isUnit_iff_ne_zero, isUnit_map_iff]
    exact not_not.symm
  · intro i j
    change coeff (f (z j)) {i} = _
    simpa only [eq_comm (a := i)] using hd j i

end ScottishThirty.Graph
end
