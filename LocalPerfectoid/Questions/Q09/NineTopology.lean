module

public import LocalPerfectoid.Shared.NineChart
public import LocalPerfectoid.Shared.NineBound
public import LocalPerfectoid.Shared.NineQuestion
public import TauCeti.RingTheory.Huber.Adic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.FiniteModule

@[expose] public section

namespace ScottishNine

open TauCeti.Huber ScottishBookQuestions LocalPerfectoid.IntegralChoice

universe u

/-! # From algebraic chart estimates to a finite étale counterexample

The source and target carry their principal adic topologies, and the integral
elements on each side are the whole ring. The completed chart criterion
transfers the estimates from the algebraic localizations to rational sections.
-/

section AdicChart

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- The adic model has the given generator, transported into the top subring. -/
theorem adic_principal (π : A) (h : IsAdic (Ideal.span {π})) :
    let P := PairOfDefinition.adic _ h (Submodule.fg_span_singleton π)
    ∃ p : P.ringOfDefinition, (p : A) = π ∧ P.idealOfDefinition = Ideal.span {p} := by
  intro P
  have hP : P.ringOfDefinition = ⊤ := PairOfDefinition.adic_ringOfDefinition _ h _
  have mem (a : A) : a ∈ P.ringOfDefinition := by rw [hP]; exact Subring.mem_top _
  refine ⟨⟨π, mem π⟩, rfl, ?_⟩
  ext x
  have hx : x ∈ P.idealOfDefinition ↔ (x : A) ∈ Ideal.span {π} :=
    PairOfDefinition.mem_adic_idealOfDefinition _ h _
  rw [hx, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, mem y⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

variable [IsTopologicalRing A]

/-- The estimate `Bound` is precisely uniformity of the completed chart. -/
theorem adic_chart_uniform_iff_bound (π : A) (h : IsAdic (Ideal.span {π}))
    (T : Finset A) (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    let P := PairOfDefinition.adic _ h (Submodule.fg_span_singleton π)
    IsUniform (P.completionLocObj T s (Localization.Away s)
      (P.hasDenominatorPower_of_isOpen_span T s _ hT)) ↔ Bound π T s := by
  intro P
  have hP : P.ringOfDefinition = ⊤ := PairOfDefinition.adic_ringOfDefinition _ h _
  obtain ⟨⟨p, hp⟩, he, hI⟩ := adic_principal π h
  change p = π at he
  subst p
  exact completed_chart_uniform_iff_top P hP π hI T s hT

/-- The singleton numerator comprising the generator is admissible. -/
theorem isOpen_generator (π : A) (h : IsAdic (Ideal.span {π})) :
    IsOpen (Ideal.span (({π} : Finset A) : Set A) : Set A) := by
  simpa only [Finset.coe_singleton, pow_one] using (isAdic_iff.mp h).1 1

/-- In the adic topology the entire ring is a ring of integral elements. -/
theorem isRingOfIntegralElements_top [IsHuberRing A] (π : A) (h : IsAdic (Ideal.span {π})) :
    IsRingOfIntegralElements (⊤ : Subring A) where
  isOpen := by simp
  isIntegrallyClosedIn := Subring.isIntegrallyClosedIn_iff.mpr fun _ _ => Subring.mem_top _
  le_powerBoundedSubring := by
    let P := PairOfDefinition.adic _ h (Submodule.fg_span_singleton π)
    rw [← PairOfDefinition.adic_ringOfDefinition _ h (Submodule.fg_span_singleton π)]
    exact P.le_powerBoundedSubring

end AdicChart

section Finite

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

/-- The principal adic topology downstairs induces the principal adic
topology upstairs as the finite module topology. -/
theorem isModuleTopology_adic (π : A) :
    letI := (Ideal.span {π}).adicTopology
    letI := (Ideal.span {algebraMap A B π}).adicTopology
    IsModuleTopology A B := by
  let _ := (Ideal.span {π}).adicTopology
  have h : IsAdic (Ideal.span {π}) := rfl
  let _ := moduleTopology A B
  have hB := h.isAdic_map_algebraMap (A := B)
  rw [Ideal.map_span, Set.image_singleton] at hB
  exact IsModuleTopology.mk (τA := (Ideal.span {algebraMap A B π}).adicTopology) (Eq.symm hB)

/-- A finite algebra over a full plus ring also has full plus ring. -/
theorem finiteAlgebra_plus_top [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [TopologicalSpace B] [IsModuleTopology A B] [IsTopologicalRing B] [IsHuberRing B]
    (S : Pair A) (hS : S.plus = ⊤) : (S.finiteAlgebra B).plus = ⊤ := by
  refine (Subring.eq_top_iff' _).mpr fun x => ?_
  rw [Pair.mem_finiteAlgebra_plus]
  let φ := (algebraMap A B).codRestrict (S.plus.map (algebraMap A B))
    (fun a => Subring.mem_map.mpr ⟨a, by rw [hS]; exact Subring.mem_top _, rfl⟩)
  have hx : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  exact hx.map_of_comp_eq φ (RingHom.id B) (RingHom.ext fun _ => rfl)

variable [Algebra.Etale A B]

/-- Explicit witnesses on the original rings with their principal adic
topologies. The underlying map is exactly the given algebra map. -/
theorem adic_witness_of_bound (π : A) (hA : ∀ (T : Finset A) (s : A), Bound π T s)
    (hB : ∃ s : B, ¬ Bound (algebraMap A B π) {algebraMap A B π} s) :
    letI := (Ideal.span {π}).adicTopology
    letI := (Ideal.span {algebraMap A B π}).adicTopology
    letI := isHuberRing_adicTopology (Ideal.span {π}) (Submodule.fg_span_singleton π)
    letI := isHuberRing_adicTopology (Ideal.span {algebraMap A B π})
      (Submodule.fg_span_singleton (algebraMap A B π))
    ∃ (S : Pair A) (T : Pair B) (f : S.Hom T) (P : PairOfDefinition A) (Q : PairOfDefinition B),
      S.plus = ⊤ ∧ T.plus = ⊤ ∧ f.toRingHom = algebraMap A B ∧ f.IsFiniteEtale ∧
      RationalSectionsUniform P S.plus ∧ ¬ RationalSectionsUniform Q T.plus := by
  let _ := (Ideal.span {π}).adicTopology
  let _ := (Ideal.span {algebraMap A B π}).adicTopology
  have _ := isHuberRing_adicTopology (Ideal.span {π}) (Submodule.fg_span_singleton π)
  have _ := isHuberRing_adicTopology (Ideal.span {algebraMap A B π})
    (Submodule.fg_span_singleton (algebraMap A B π))
  have _ := isModuleTopology_adic (B := B) π
  let b := algebraMap A B π
  have ha : IsAdic (Ideal.span {π}) := rfl
  have hb : IsAdic (Ideal.span {b}) := rfl
  let P := PairOfDefinition.adic _ ha (Submodule.fg_span_singleton π)
  let Q := PairOfDefinition.adic _ hb (Submodule.fg_span_singleton b)
  let S : Pair A := ⟨⊤, isRingOfIntegralElements_top π ha⟩
  let T := S.finiteAlgebra B
  refine ⟨S, T, Pair.finiteAlgebra.algebraHom S B, P, Q, rfl, finiteAlgebra_plus_top S rfl,
    Pair.finiteAlgebra.algebraHom_toRingHom S B, Pair.finiteAlgebra.isFiniteEtale_algebraHom S B,
    (uniform_iff P S.isRingOfIntegralElements).mpr ?_, ?_⟩
  · intro R s ho
    exact (adic_chart_uniform_iff_bound π ha R s ho).mpr (hA R s)
  · intro ht
    obtain ⟨s, hs⟩ := hB
    exact hs ((adic_chart_uniform_iff_bound b hb {b} s (isOpen_generator b hb)).mp
      ((uniform_iff Q T.isRingOfIntegralElements).mp ht {b} s (isOpen_generator b hb)))

/-- The algebraic estimates suffice to refute Problem 9 for Huber pairs. -/
theorem not_question9_of_bound (π : A) (hA : ∀ (T : Finset A) (s : A), Bound π T s)
    (hB : ∃ s : B, ¬ Bound (algebraMap A B π) {algebraMap A B π} s) :
    ¬ Question9.{u} := by
  let _ := (Ideal.span {π}).adicTopology
  let _ := (Ideal.span {algebraMap A B π}).adicTopology
  have _ := isHuberRing_adicTopology (Ideal.span {π}) (Submodule.fg_span_singleton π)
  have _ := isHuberRing_adicTopology (Ideal.span {algebraMap A B π})
    (Submodule.fg_span_singleton (algebraMap A B π))
  obtain ⟨S, T, f, P, Q, -, -, -, hf, hP, hQ⟩ := adic_witness_of_bound π hA hB
  exact fun h => hQ (h S T f hf P Q hP)

end Finite

end ScottishNine
