module

public import LocalPerfectoid.Questions.Q21.Stalk
public import Mathlib.Topology.Sheaves.Sheafify

/-! # The obstruction persists on the associated sheaf of rings

This is the ordinary sheafification on the topological space of valuations.
We do not assume sheafiness or put any topology on its sections.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  LocalPerfectoid.Sparse LocalPerfectoid.Fibres CategoryTheory TopologicalSpace Opposite

variable {X : TopCat.{0}} {F : X.Presheaf CommRingCat.{0}} {p : ℕ} {x : X}

/-- Sheafification preserves the obstruction for the *same* global section. -/
theorem MissingRoot.sheafify (h : MissingRoot F x p) :
    MissingRoot (CategoryTheory.sheafify (Opens.grothendieckTopology X) F) x p := by
  let α := toSheafify (Opens.grothendieckTopology X) F
  let f := (TopCat.Presheaf.stalkFunctor CommRingCat x).map α
  have : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat F
  obtain ⟨t,ht⟩ := h
  refine ⟨α.app (op ⊤) t,fun b hb ↦ ?_⟩
  apply ht ((inv f).hom b)
  rw [← map_pow,hb,← TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact (asIso f).hom_inv_id_apply _

/-- In characteristic p even an abstract ring isomorphism with the
sections of an affinoid perfectoid model would force a p-th root. -/
theorem MissingRoot.no_model [hp : Fact p.Prime] (h : MissingRoot F x p)
    (U : Opens X) (hx : x ∈ U) {R : Type} [CommRing R] [CharP R p]
    (f : R →+* F.obj (op U)) (B : Type) [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] (q : ℕ) [hq : Fact q.Prime]
    [IsPerfectoidTateRing q B] : ¬ Nonempty (B ≃+* F.obj (op U)) := by
  rintro ⟨e⟩
  have hf : (p : B) = 0 := by
    simpa only [map_natCast,map_zero] using
      congrArg (e.symm.toRingHom.comp f) (CharP.cast_eq_zero R p)
  have hB : PerfectRing B p := by
    rcases subsingleton_or_nontrivial B with hb|hb
    · exact ⟨Function.bijective_of_subsingleton _⟩
    have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hf
    have eq := perfectoid_prime_eq B p hq.out
    subst q
    exact isPerfectoidTateRing_iff_perfectRing.mp inferInstance
  have : PerfectRing (F.obj (op U)) p := e.toMulEquiv.perfectRing p
  exact h.on_open U hx PerfectRing.bijective_frobenius.surjective

namespace Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] [CharP K p]

abbrev associated (P : PairOfDefinition (A p c)) :
    (TopCat.of ↥(spa (powerBoundedSubring (A p c)))).Presheaf CommRingCat.{0} :=
  CategoryTheory.sheafify (Opens.grothendieckTopology ↥(spa (powerBoundedSubring (A p c))))
    (presentationLimitPresheafInCommRingCat P (powerBoundedSubring (A p c)))

/-- Every open neighbourhood of the branch point has imperfect sections,
including after ordinary ring sheafification. -/
theorem imperfect_after_sheafification :
    ∃ x : spa (powerBoundedSubring (A p c)), ∀ P : PairOfDefinition (A p c),
      MissingRoot (associated p c P) x p := by
  obtain ⟨x,hx⟩ := missing_root p c
  exact ⟨x,fun P ↦ (hx P).sheafify⟩

set_option maxHeartbeats 900000 in
/-- No neighbourhood of this point, for any choice of pair of definition,
has sheafified sections isomorphic to a perfectoid Tate ring at any prime. -/
theorem no_model_after_sheafification :
    ∃ x : spa (powerBoundedSubring (A p c)), ∀ P : PairOfDefinition (A p c),
      ∀ U : Opens ↥(spa (powerBoundedSubring (A p c))), x ∈ U →
      ∀ (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
        [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
        (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q B],
        ¬ Nonempty (B ≃+* (associated p c P).obj (op U)) := by
  obtain ⟨x,hx⟩ := imperfect_after_sheafification p c
  refine ⟨x,?_⟩
  intro P U hu
  let R := A p c
  let S := powerBoundedSubring R
  let F := presentationLimitPresheafInCommRingCat P S
  let f : R →+* F.obj (op U) :=
    ((forget₂ TopCommRingCat CommRingCat).map
      (eqToHom (CompleteSeparatedTopCommRingCat.of_obj R).symm) ≫
    (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
      (toPresentationLimit (P := P) S U) ≫
    eqToHom (presentationLimitPresheafInCommRingCat_obj P S (op U)).symm).hom
  let α := toSheafify (Opens.grothendieckTopology ↥(spa S)) F
  have : CharP R p := ramified_char p c
  exact (hx P).no_model U hu ((α.app (op U)).hom.comp f)

end Gauss
end ScottishTwentyOne
end
