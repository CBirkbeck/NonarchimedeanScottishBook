module

public import LocalPerfectoid.Questions.Q37.ThirtySevenRoot
public import LocalPerfectoid.Questions.Q37.ThirtySevenField
public import LocalPerfectoid.Questions.Q37.ThirtySevenStrong

/-!
# Existence of the nonuniform strongly noetherian Tate field

The same example carries a formal square root with no restricted denominator.
-/

public section

namespace ScottishThirtySeven

open TauCeti.Huber Filter Topology PowerSeries

theorem Differential.nonuniform {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CharP K 2] (S : Differential K) : ¬IsUniform S.A := by
  intro h
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := S.A)
  obtain ⟨C, hC⟩ := hπ.isBounded_iff_forall_norm_le.mp h.isBounded_setOf_isPowerBounded
  obtain ⟨i, hi⟩ := S.D_unbounded C
  have he : S.incl (S.element i) = S.v i := rfl
  apply hi.not_ge
  rw [← he]
  refine (S.D_le _ i).trans (hC (S.element i) ?_)
  apply IsPowerBounded.of_pow (show 2 ≠ 0 by decide)
  apply IsPowerBounded.of_norm_le_one
  rw [← S.square_incl, S.norm_square, he]
  exact pow_le_one₀ (norm_nonneg _) (S.v_le i)

/-- A complete strongly noetherian Tate ring which is a field as a ring
and is not uniform. The formal square root has no restricted denominator. -/
theorem exists_field :
    ∃ (A : Type) (_ : Field A) (_ : CharP A 2) (_ : UniformSpace A)
        (_ : IsUniformAddGroup A) (_ : NonarchimedeanRing A) (_ : T2Space A)
        (_ : CompleteSpace A) (_ : IsTateRing A) (_ : IsStronglyNoetherian A),
        ¬IsUniform A ∧ ∃ g : PowerSeries A,
          Tendsto (fun i => coeff i (g ^ 2)) atTop (𝓝 0) ∧
          ∀ q b : PowerSeries A, q ≠ 0 →
            Tendsto (fun i => coeff i q) atTop (𝓝 0) →
            Tendsto (fun i => coeff i b) atTop (𝓝 0) → q * g ≠ b := by
  obtain ⟨K, _, _, _, _, π, u, d, hπ, hdπ, hu, hm, hc, hd⟩ := differential_field
  let S := weighted π u d hπ hdπ hu hm hc hd
  have h : IsStronglyNoetherian S.A :=
    strong_field S.A (Field.toIsField _) K S.square S.norm_square S.incl S.square_incl
  exact ⟨S.A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, h, S.nonuniform, S.root, S.root_square,
    S.no_denominator⟩

end ScottishThirtySeven
