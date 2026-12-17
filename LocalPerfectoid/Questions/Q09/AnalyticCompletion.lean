module

public import LocalPerfectoid.Questions.Q09.Completion
public import LocalPerfectoid.Questions.Q09.AdicDescent
import LocalPerfectoid.Questions.Q09.AnalyticStrict
public import LocalPerfectoid.Questions.Q09.NineComplete

/-! # Reduction of analytic finite étale ascent to the complete Hausdorff case

The unit ideal condition on topologically nilpotent elements is preserved by
continuous maps. The algebraic base change to the completion is again finite
étale in its finite module topology. Completion transports stable uniformity
for each of the two pairs independently.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open TauCeti.Huber UniformSpace ScottishBookQuestions LocalPerfectoid.IntegralChoice

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [TopologicalSpace A]
  [TopologicalSpace B]

/-- The complete Hausdorff version of analytic ascent on rational charts. -/
def CompleteAscent : Prop :=
  ∀ (R : Type u) (D : Type v) [CommRing R] [CommRing D] [UniformSpace R] [UniformSpace D]
    [IsUniformAddGroup R] [IsUniformAddGroup D] [IsTopologicalRing R] [IsTopologicalRing D]
    [IsHuberRing R] [IsHuberRing D] [CompleteSpace R] [CompleteSpace D] [T2Space R] [T2Space D]
    [Algebra R D] [Module.Finite R D] [Algebra.Etale R D] [IsModuleTopology R D],
    Ideal.span {x : R | IsTopologicallyNilpotent x} = ⊤ →
    Ideal.span {x : D | IsTopologicallyNilpotent x} = ⊤ →
    ∀ (P : PairOfDefinition R) (Q : PairOfDefinition D), UniformCharts P → UniformCharts Q

variable [IsTopologicalRing A] [IsTopologicalRing B] [IsHuberRing A] [IsHuberRing B]
  {S : Pair A} {T : Pair B} {φ : S.Hom T}

section

attribute [-instance] UniformSpace.Completion.instSMul

/-- Analytic ascent on complete Hausdorff algebras suffices for all
analytic Huber pairs. No separation is assumed in the input. -/
theorem ascent_of_complete (H : CompleteAscent.{u, v}) (hφ : φ.IsFiniteEtale)
    (ha : Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤)
    (P : PairOfDefinition A) (Q : PairOfDefinition B)
    (h : RationalSectionsUniform P S.plus) : RationalSectionsUniform Q T.plus := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : Algebra.Etale A B := hφ.etale
  have : IsModuleTopology A B := hφ.isModuleTopology
  let := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let := (Completion.mapRingHom (algebraMap A B) (continuous_algebraMap A B)).toAlgebra
  obtain ⟨hf, he, hm⟩ := completed_finite_etale A B
  obtain ⟨P'⟩ := IsHuberRing.nonempty_pairOfDefinition (A := Completion A)
  obtain ⟨Q'⟩ := IsHuberRing.nonempty_pairOfDefinition (A := Completion B)
  have ha' := span_map ha (f := (Completion.coeRingHom : A →+* Completion A))
    (Completion.continuous_coe A)
  have hb' := span_map ha' (continuous_algebraMap (Completion A) (Completion B))
  have h' := (rationalSectionsUniform_completion_iff P P' S).mpr h
  apply (rationalSectionsUniform_completion_iff Q Q' T).mp
  apply (uniform_iff Q' T.completion.isRingOfIntegralElements).mpr
  exact H _ _ ha' hb' P' Q' ((uniform_iff P' S.completion.isRingOfIntegralElements).mp h')

end

/-- Under the same complete ascent statement, faithfully flat finite étale
maps preserve and reflect stable uniformity for all analytic Huber pairs. -/
theorem iff_of_complete (H : CompleteAscent.{u, v}) (hφ : φ.IsFiniteEtale)
    (hff : letI := φ.toRingHom.toAlgebra; Module.FaithfullyFlat A B)
    (ha : Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤)
    (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    RationalSectionsUniform P S.plus ↔ RationalSectionsUniform Q T.plus :=
  ⟨ascent_of_complete H hφ ha P Q, problem9_huber_descent hφ hff P Q⟩

/-- The analytic variant for arbitrary Huber pairs is equivalent to the
complete Hausdorff formulation on finite étale algebras. -/
theorem completeAscent_iff : CompleteAscent.{u, v} ↔
    ∀ {R : Type u} {D : Type v}
      [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
      [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
      (S : Pair R) (T : Pair D) (φ : S.Hom T), φ.IsFiniteEtale →
      Ideal.span {x : R | IsTopologicallyNilpotent x} = ⊤ →
      ∀ (P : PairOfDefinition R) (Q : PairOfDefinition D),
        RationalSectionsUniform P S.plus → RationalSectionsUniform Q T.plus := by
  constructor
  · intro H R D _ _ _ _ _ _ _ _ S T φ hφ
    exact ascent_of_complete H hφ
  · intro H R D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha _ P Q hP
    let S := Pair.powerBounded R
    have hφ := Pair.finiteAlgebra.isFiniteEtale_algebraHom S D
    exact (uniform_iff Q (S.finiteAlgebra D).isRingOfIntegralElements).mp
      (H S _ _ hφ ha P Q ((uniform_iff P S.isRingOfIntegralElements).mpr hP))

end ScottishNine.Analytic
end
