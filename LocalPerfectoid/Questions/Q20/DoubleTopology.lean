module

public import LocalPerfectoid.Questions.Q20.Double
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology
public import TauCeti.RingTheory.Huber.Subring
public import TauCeti.RingTheory.Huber.Prod

/-! # Topology on the double of a Tate ring along an ideal

The double has the subspace topology from the product, whether or not
the ideal is finitely generated. Its elements integral over the base
power-bounded subring are exactly the componentwise power-bounded pairs.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double
open Filter Topology Function TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace Polynomial
open scoped Pointwise

variable {P : Type} [CommRing P] (J : Ideal P)

/-- The double is always integral over the diagonal copy of P. -/
theorem integral : Algebra.IsIntegral P (ring P J) :=
  Algebra.IsIntegral.of_injective (ring P J).val Subtype.val_injective

variable [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]

instance : IsTopologicalRing (ring P J) :=
  inferInstanceAs (IsTopologicalRing (ring P J).toSubring)

instance : IsUniformAddGroup (ring P J) :=
  inferInstanceAs (IsUniformAddGroup (ring P J).toSubring)

omit [IsUniformAddGroup P] in
theorem isTateRing : IsTateRing (ring P J) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := P)
  let u := Units.map (algebraMap P (P × P)).toMonoidHom hπ.isUnit.unit
  apply (ring P J).toSubring.isTateRing_of_isPseudoUniformizer u
  · exact isPseudoUniformizer_prod_iff.mpr ⟨hπ, hπ⟩
  · exact (ring P J).algebraMap_mem _
  · exact (ring P J).algebraMap_mem _

omit [IsUniformAddGroup P] in
theorem powerBounded_iff (x : ring P J) :
    IsPowerBounded x ↔ IsPowerBounded x.val.1 ∧ IsPowerBounded x.val.2 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := P)
  have hu : IsPseudoUniformizer (algebraMap P (P × P) π) :=
    isPseudoUniformizer_prod_iff.mpr ⟨hπ, hπ⟩
  exact ((ring P J).toSubring.isPowerBounded_coe_iff hu
    ((ring P J).algebraMap_mem _) (x := x)).symm.trans isPowerBounded_prod_iff

omit [IsUniformAddGroup P] [IsTateRing P] in
theorem completeSpace [CompleteSpace P] (hc : IsClosed (J : Set P)) :
    CompleteSpace (ring P J) := by
  have he : (ring P J : Set (P × P)) = (fun z : P × P ↦ z.1 - z.2) ⁻¹' (J : Set P) :=
    Set.ext fun _ ↦ mem P J
  have hd : IsClosed (ring P J : Set (P × P)) := by
    rw [he]
    exact hc.preimage (continuous_fst.sub continuous_snd)
  exact hd.isComplete.completeSpace_coe

omit [IsUniformAddGroup P] in
theorem isUniform [IsUniform P] : IsUniform (ring P J) := by
  apply isUniform_iff.mpr
  refine ((ring P J).toSubring.isBounded_preimage_subtype
    (IsUniform.isBounded_setOf_isPowerBounded (A := P × P))).subset ?_
  exact fun x hx ↦ isPowerBounded_prod_iff.mpr ((powerBounded_iff J x).mp hx)

omit [IsUniformAddGroup P] in
theorem integral_iff (x : ring P J) :
    IsIntegral (powerBoundedSubring P) x ↔ IsPowerBounded x := by
  rw [powerBounded_iff]
  constructor
  · intro hx
    have h (f : ring P J →ₐ[P] P) : IsPowerBounded (f x) := by
      have hi : IsIntegral (powerBoundedSubring P) (f x) := hx.map f
      exact isPowerBounded_of_isIntegral hi
    exact ⟨h ((AlgHom.fst P P P).comp (ring P J).val),
      h ((AlgHom.snd P P P).comp (ring P J).val)⟩
  · rintro ⟨h₁, h₂⟩
    let u : powerBoundedSubring P := ⟨x.val.1, mem_powerBoundedSubring.mpr h₁⟩
    let v : powerBoundedSubring P := ⟨x.val.2, mem_powerBoundedSubring.mpr h₂⟩
    refine ⟨(X - C u) * (X - C v), (monic_X_sub_C u).mul (monic_X_sub_C v), ?_⟩
    rw [← aeval_def, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C]
    apply Subtype.ext
    exact Prod.ext (show (x.val.1 - x.val.1) * (x.val.1 - x.val.2) = 0 by simp)
      (show (x.val.2 - x.val.1) * (x.val.2 - x.val.2) = 0 by simp)

end ScottishTwenty.Ordinary.Double
end
