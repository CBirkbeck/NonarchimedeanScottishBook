module

public import LocalPerfectoid.Questions.Q09.TateGraph
public import LocalPerfectoid.Questions.Q09.AnalyticInduction
public import LocalPerfectoid.Questions.Q09.AnalyticGraph
public import LocalPerfectoid.Questions.Q09.AnalyticCompletion
public import LocalPerfectoid.Questions.Q09.AnalyticSeries
public import LocalPerfectoid.Questions.Q09.TensorSteps

/-!
# Analytic ascent from Tate graph regularity

Choose finitely many topologically nilpotent generators of one and include
their powers as auxiliary numerators. Each Tate chart and each overlap has
one such numerator invertible. On the overlaps only, first Koszul exactness
is needed to descend the simultaneous graph quotient.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open TauCeti.Huber Topology ScottishNine.Laurent ScottishNine.Branch
open ScottishBookQuestions TensorProduct

section BaseChange

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {n : ℕ} {D B C E : Type} [CommRing D] [CommRing B] [CommRing C] [CommRing E]

private theorem right_bc [Algebra A D] [Algebra A B] (l : D →ₐ[A] B) (x : R) :
    bc R l (rightIn A R D x) = rightIn A R B x := by
  change bc R l ((1 : D) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] x
  rw [bc_tmul,map_one]

variable [Module.Finite A R]
    [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsHuberRing D]

private def baseGraph (σ : A →+* D) (g : R) (f : Fin n → R) : Prop :=
  letI := σ.toAlgebra
  letI := moduleTopology D (D ⊗[A] R)
  letI : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  letI := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  letI : IsHuberRing (D ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := D)
  graph_good (rightIn A R D g) (rightIn A R D ∘ f)

private def baseKoszul (σ : A →+* D) (g : R) (f : Fin n → R) : Prop :=
  letI := σ.toAlgebra
  letI := moduleTopology D (D ⊗[A] R)
  letI : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  letI := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  letI : IsHuberRing (D ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := D)
  Syzygy (equations (rightIn A R D g) (rightIn A R D ∘ f))

variable [Algebra.Etale A R] [CompleteSpace D] [T2Space D]

set_option maxHeartbeats 1800000 in
private theorem leaf (σ : A →+* D) {P : PairOfDefinition D}
    (hP : UniformCharts P) {s : A} (hs : IsPseudoUniformizer (σ s)) {m : ℕ}
    (g : R) (f : Fin n → R) (hf : (algebraMap A R s) ^ m ∈ Set.range f) :
    baseGraph σ g f ∧ baseKoszul σ g f := by
  have : IsTateRing D := ⟨σ s, hs⟩
  have : IsStablyUniform D := (isStablyUniform_iff_forall_isUniform_completionLocObj P).mpr hP
  let := σ.toAlgebra
  let := moduleTopology D (D ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (D ⊗[A] R) := IsTateRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := D) R
  apply tate_graph D (D ⊗[A] R) (rightIn A R D g) (rightIn A R D ∘ f) (σ s ^ m)
    (hs.isUnit.pow m)
  obtain ⟨i,hi⟩ := hf
  refine ⟨i, ?_⟩
  have he : rightIn A R D (algebraMap A R s) = algebraMap D (D ⊗[A] R) (σ s) := by
    let e : R →ₐ[A] D ⊗[A] R := Algebra.TensorProduct.includeRight
    exact (e.commutes s).trans (IsScalarTower.algebraMap_apply A D _ s)
  rw [Function.comp_apply,hi,map_pow,map_pow,he]

variable [UniformSpace B] [UniformSpace C] [UniformSpace E]
    [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing E]
    [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup E]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
    [IsHuberRing B] [IsHuberRing C] [IsHuberRing E]
    [T2Space B] [T2Space C] [T2Space E]

set_option maxHeartbeats 3600000 in
private theorem glue (σ : A →+* D) (g : R) (f : Fin n → R)
    {l : D →+* B} {r : D →+* C} {p : B →+* E} {q : C →+* E}
    (ha : Ideal.span {x : D | IsTopologicallyNilpotent x} = ⊤)
    (H : StrictCut l r p q)
    (hB : baseGraph (l.comp σ) g f) (hC : baseGraph (r.comp σ) g f)
    (hE : baseGraph (p.comp (l.comp σ)) g f)
    (hK : baseKoszul (p.comp (l.comp σ)) g f) : baseGraph σ g f := by
  let := σ.toAlgebra
  let := (l.comp σ).toAlgebra
  let := (r.comp σ).toAlgebra
  let := (p.comp (l.comp σ)).toAlgebra
  let L : D →ₐ[A] B := { l with commutes' := fun _ ↦ rfl }
  let S : D →ₐ[A] C := { r with commutes' := fun _ ↦ rfl }
  let P : B →ₐ[A] E := { p with commutes' := fun _ ↦ rfl }
  let Q : C →ₐ[A] E := { q with commutes' := fun a ↦ (H.comm (σ a)).symm }
  let := moduleTopology D (D ⊗[A] R)
  let := moduleTopology B (B ⊗[A] R)
  let := moduleTopology C (C ⊗[A] R)
  let := moduleTopology E (E ⊗[A] R)
  have : IsModuleTopology D (D ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing D (D ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (D ⊗[A] R)
  have : IsUniformAddGroup (D ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (D ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := D)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := D) R
  have : IsModuleTopology B (B ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] R)
  have : IsUniformAddGroup (B ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (B ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := B) R
  have : IsModuleTopology C (C ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing C (C ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (C ⊗[A] R)
  have : IsUniformAddGroup (C ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (C ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := C)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := C) R
  have : IsModuleTopology E (E ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing E (E ⊗[A] R)
  let := IsTopologicalAddGroup.rightUniformSpace (E ⊗[A] R)
  have : IsUniformAddGroup (E ⊗[A] R) := isUniformAddGroup_of_addCommGroup
  have : IsHuberRing (E ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := E)
  obtain ⟨_, _⟩ := complete_tensor (A := A) (D := E) R
  have ht := strict_tensor (l := L) (r := S) (p := P) (q := Q) R ha H
  have := IsModuleTopology.toContinuousSMul D (D ⊗[A] R)
  have hDR := span_map ha (continuous_algebraMap D (D ⊗[A] R))
  apply graph_good.descend hDR ht (rightIn A R D g) (rightIn A R D ∘ f)
  · simpa only [Function.comp_def,right_bc] using! hB
  · simpa only [Function.comp_def,right_bc] using! hC
  · have he : graph_good (rightIn A R E g) (rightIn A R E ∘ f) := hE
    simpa only [Function.comp_def,right_bc] using! he.1
  · simpa only [Function.comp_def,right_bc] using! hK

end BaseChange

section Ascent

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Module.Finite A R] [Algebra.Etale A R]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsHuberRing A]
    [CompleteSpace A] [T2Space A]

set_option maxHeartbeats 2600000 in
private theorem graph_id {P : PairOfDefinition A} (hP : UniformCharts P)
    (S : Finset A) (hne : S.Nonempty) (hs : ∀ s ∈ S, IsTopologicallyNilpotent s)
    (h : Ideal.span (S : Set A) = ⊤)
    {m n : ℕ} (g : R) (f : Fin n → R) (hf : ∀ s ∈ S, (algebraMap A R s) ^ m ∈ Set.range f) :
    baseGraph (RingHom.id A) g f := by
  refine tate_induction (A := A) (fun φ ↦ baseGraph φ g f) S hne hs ?_ ?_ hP
    (RingHom.id A) continuous_id (T := S) (Finset.Subset.refl _) ?_
  · intro D _ _ _ _ _ _ _ φ _ Q hQ s hss hφ
    exact (leaf φ hQ hφ g f (hf s hss)).1
  · intro D B C E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        φ l r p q _ ha H PE hE s hss hφ hb hc
    have hu : IsPseudoUniformizer ((p.comp (l.comp φ)) s) := by
      rw [RingHom.comp_apply,RingHom.comp_apply,H.comm]
      exact hφ
    obtain ⟨hg,hk⟩ := leaf (p.comp (l.comp φ)) hE hu g f (hf s hss)
    exact glue φ g f ha H hb hc hg hk
  · simpa using h

variable [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R] [IsModuleTopology A R]

omit [Algebra.Etale A R] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
private theorem of_graph_id {n : ℕ} (g : R) (f : Fin n → R)
    (h : baseGraph (RingHom.id A) g f) : graph_good g f := by
  let := moduleTopology A (A ⊗[A] R)
  have : IsModuleTopology A (A ⊗[A] R) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A (A ⊗[A] R)
  have : IsHuberRing (A ⊗[A] R) := IsHuberRing.of_isModuleTopology (A := A)
  let e := Algebra.TensorProduct.lid A R
  have hm : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hn : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact transport e.symm.toRingEquiv hn hm g f h

end Ascent

/-- Analytic ascent on complete Hausdorff rings.
The zero ring is included by adjoining zero to the finite generating family. -/
theorem complete_ascent : CompleteAscent.{0,0} := by
  classical
  intro A R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA _ P Q hP
  obtain ⟨T,hT,hgen⟩ := (Ideal.span_eq_top_iff_finite _).mp hA
  let S := insert 0 T
  have hne : S.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  have hs : ∀ s ∈ S, IsTopologicallyNilpotent s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact IsTopologicallyNilpotent.zero
    · exact hT hs
  have h : Ideal.span (S : Set A) = ⊤ := top_unique
    (hgen.ge.trans (Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))))
  have := IsModuleTopology.toContinuousSMul A R
  apply uniform_charts_of_graph_map hA (algebraMap A R) (continuous_algebraMap A R) Q S hs
  intro m n g f hf
  exact of_graph_id g f (graph_id hP S hne hs h g f hf)

end ScottishNine.Analytic

namespace ScottishNine
open TauCeti.Huber LocalPerfectoid.IntegralChoice
variable {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsHuberRing A] [IsHuberRing B]
    {S : Pair A} {T : Pair B} {φ : S.Hom T}

/-- Finite étale ascent for analytic Huber pairs. Analyticity is imposed
only on the base. No completeness or separation hypothesis is needed. -/
theorem problem9_analytic_ascent (hφ : φ.IsFiniteEtale)
    (ha : Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤)
    (P : PairOfDefinition A) (Q : PairOfDefinition B)
    (h : RationalSectionsUniform P S.plus) : RationalSectionsUniform Q T.plus :=
  Analytic.ascent_of_complete Analytic.complete_ascent hφ ha P Q h

/-- Faithfully flat finite étale invariance over an analytic Huber ring. -/
theorem problem9_analytic_iff (hφ : φ.IsFiniteEtale)
    (hff : letI := φ.toRingHom.toAlgebra; Module.FaithfullyFlat A B)
    (ha : Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤)
    (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    RationalSectionsUniform P S.plus ↔ RationalSectionsUniform Q T.plus :=
  Analytic.iff_of_complete Analytic.complete_ascent hφ hff ha P Q

end ScottishNine
end
