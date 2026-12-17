module
public import LocalPerfectoid.Questions.Q25.TwentyFiveAffinoid
public import LocalPerfectoid.Questions.Q21.Sections

/-! # Local density in the rings of perfectoid affinoid charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open CategoryTheory Topology TopologicalSpace
open ScottishTwentyOne.Tilde

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (P : PairOfDefinition A)

abbrev LocalSections (U : Opens (spa S.plus)) :=
  presentationLimit (P := Q) S.plus U

def coeff (U : Opens (spa S.plus)) : B →+* LocalSections S Q U :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫
    (toPresentationLimit (P := Q) S.plus U).hom).val

section Pull
variable (φ : A →+* B) (hc : Continuous φ)
    (hp : ∀ a ∈ powerBoundedSubring A, φ a ∈ S.plus)
    {V : Opens (Space A)} {U : Opens (spa S.plus)}
    (h : U ≤ (Opens.map (spaComapTopHom φ hc hp)).obj V)

/-- Pull back a section on an arbitrary open and restrict on the target. -/
def pull : Sections P V →+* LocalSections S Q U :=
  (presentationLimitComap (P := P) (P' := Q) φ hc hp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V ≫
    presentationLimitMap h).hom.val

omit [CompleteSpace A] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem pull_cont : Continuous (pull S hs Q hQ P φ hc hp h) :=
  (presentationLimitComap (P := P) (P' := Q) φ hc hp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V ≫
    presentationLimitMap h).hom.property

theorem pull_scalar (a : A) :
    pull S hs Q hQ P φ hc hp h (scalar P V a) = coeff S Q U (φ a) := by
  let m := presentationLimitComap (P := P) (P' := Q) φ hc hp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V
  have key : eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
      (toPresentationLimit (P := P) (powerBoundedSubring A) V ≫ m ≫ presentationLimitMap h).hom =
      (⟨φ, hc⟩ : TopCommRingCat.of A ⟶ TopCommRingCat.of B) ≫
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫
        (toPresentationLimit (P := Q) S.plus U).hom := by
    unfold m
    rw [toPresentationLimit_comp_presentationLimitComap_assoc,
      toPresentationLimit_comp_presentationLimitMap]
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (fun f ↦ f.val a) key
end Pull

/-- The allowed approximants are genuine pullbacks from any open neighbourhood
of the image at any stage. The section ring on the receiving chart is identified
with the given complete Hausdorff Tate ring. -/
def DenseLocal (P : ℕ → PairOfDefinition A) (ι : ℕ → A →+* B) (hc : ∀ i, Continuous (ι i))
    (hp : ∀ i, ∀ a ∈ powerBoundedSubring A, ι i a ∈ S.plus) : Prop :=
  Dense {b : B | ∃ (i : ℕ) (V : Opens (Space A))
    (h : ⊤ ≤ (Opens.map (spaComapTopHom (ι i) (hc i) (hp i))).obj V),
    coeff S Q ⊤ b ∈ Set.range (pull S hs Q hQ (P i) (ι i) (hc i) (hp i) h)}

/-- A perfectoid chart with locally dense finite-stage sections through every point
of the inverse limit. The chart and the plus ring may depend on the point. -/
def LocallyDense (f : A →+* A) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ x : Isometric.compatible f,
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
      (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
      (P : ℕ → PairOfDefinition A) (ι : ℕ → A →+* B) (hc : ∀ i, Continuous (ι i))
      (hp : ∀ i, ∀ a ∈ powerBoundedSubring A, ι i a ∈ S.plus) (y : spa S.plus),
      IsPerfectoidTateRing p B ∧ (∀ i a, ι (i + 1) (f a) = ι i a) ∧
      (∀ i, (x.val i).val = comap (ι i) y.val) ∧ DenseLocal S hs Q hQ P ι hc hp

end ScottishTwentyFive.Eventual.Local
end
