module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Evaluation of rational germs for Problem 30

A continuous homomorphism on the base that inverts the denominators at a
point and sends the allowed fractions to power-bounded elements induces a
homomorphism on the actual structure-presheaf stalk. This does not require
a separate sheafification.
-/

@[expose] public section
namespace ScottishThirty

open CategoryTheory TauCeti TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Huber.PairOfDefinition
open Filter Topology

noncomputable section

/-- Glue maps out of a directed family of rings to a map on their direct limit. -/
theorem glue {R B : Type} [CommRing R] [CommRing B] {I : Type} {D : I → Type}
    [∀ i, CommRing (D i)] (g : ∀ i, D i →+* R) (e : ∀ i, D i →+* B)
    (cover : ∀ x, ∃ i a, g i a = x)
    (refinePair : ∀ i j, ∃ (k : I) (p : D i →+* D k) (q : D j →+* D k),
      (∀ a, g k (p a) = g i a) ∧ (∀ b, g k (q b) = g j b) ∧
      (∀ a, e k (p a) = e i a) ∧ (∀ b, e k (q b) = e j b))
    (kernel : ∀ i a, g i a = 0 → e i a = 0) :
    ∃ f : R →+* B, ∀ i a, f (g i a) = e i a := by
  choose i a ha using cover
  let F (x : R) := e (i x) (a x)
  have hF (j : I) (b : D j) : F (g j b) = e j b := by
    obtain ⟨k, u, v, hu, hv, eu, ev⟩ := refinePair (i (g j b)) j
    have h := kernel k (u (a (g j b)) - v b) (by rw [map_sub, hu, hv, ha, sub_self])
    rw [map_sub, eu, ev] at h
    exact sub_eq_zero.mp h
  have pair (x y : R) : ∃ (k : I) (c d : D k), g k c = x ∧ g k d = y := by
    obtain ⟨k, u, v, hu, hv, _, _⟩ := refinePair (i x) (i y)
    exact ⟨k, u (a x), v (a y), (hu _).trans (ha _), (hv _).trans (ha _)⟩
  refine ⟨{ toFun := F
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ }, hF⟩
  · simpa only [map_one] using hF (i 0) 1
  · intro x y
    obtain ⟨k, c, d, rfl, rfl⟩ := pair x y
    rw [← map_mul, hF, hF, hF, map_mul]
  · simpa only [map_zero] using hF (i 0) 0
  · intro x y
    obtain ⟨k, c, d, rfl, rfl⟩ := pair x y
    rw [← map_add, hF, hF, hF, map_add]

/-- A sequence detected separately by homomorphisms into another ring
exhibits an infinite ascending chain of ideals. -/
theorem not_noetherian_of_detect {R B : Type} [CommRing R] [CommRing B]
    (f : ℕ → R →+* B) (a : ℕ → R) (hn : ∀ i, f i (a i) ≠ 0)
    (hz : ∀ i j, i < j → f j (a i) = 0) : ¬IsNoetherianRing R := by
  intro h
  let I : ℕ →o Ideal R :=
    ⟨fun n => ⨅ j ≥ n, RingHom.ker (f j), fun n m hnm =>
      le_iInf₂ fun j hj => iInf₂_le j (hnm.trans hj)⟩
  obtain ⟨n, he⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherianRing_iff.mp h) I
  have hm : a n ∈ I (n+1) := by
    exact Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr fun hj => hz n j hj
  rw [← he _ (Nat.le_succ n)] at hm
  exact hn n (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hm n) le_rfl)

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Ap : Subring A} {x : spa Ap}

/-- The algebraic stalk of the presentation-limit structure presheaf. -/
abbrev Stalk (P : PairOfDefinition A) (x : spa Ap) :=
  ↥((presentationLimitPresheafInCommRingCat P Ap).stalk x)

abbrev Section (p : Presentation P) :=
  ↥((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).obj
    p.completionLocObj)

abbrev Chart (P : PairOfDefinition A) (x : spa Ap) :=
  {i : PresentationIndex (P := P) Ap ⊤ // x ∈ spaBasicOpen Ap i.pres.num i.pres.den}

variable (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)

def germ (i : Chart P x) : Section i.val.pres →+* Stalk P x :=
  (presentationLimitRationalGerm hAp i.val.pres i.val.isOpen_span x i.property).hom

def res {p q : Presentation P}
    (h : spaBasicOpen Ap q.num q.den ≤ spaBasicOpen Ap p.num p.den) :
    Section p →+* Section q :=
  ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
    (homOfRationalSubsetSubset Ap hAp (spaBasicOpen_le_spaBasicOpen_iff.mp h))).hom

theorem germ_res {i j : Chart P x}
    (h : spaBasicOpen Ap j.val.pres.num j.val.pres.den ≤
      spaBasicOpen Ap i.val.pres.num i.val.pres.den) (a : Section i.val.pres) :
    germ hAp j (res hAp h a) = germ hAp i a := by
  rw [germ, germ, res, ← CommRingCat.comp_apply,
    presentationLimitRationalGerm_res hAp i.val.pres j.val.pres i.val.isOpen_span
      j.val.isOpen_span h x j.property]

omit hAp in
theorem common_chart (i j : Chart P x) :
    ∃ k : Chart P x,
      spaBasicOpen Ap k.val.pres.num k.val.pres.den ≤
        spaBasicOpen Ap i.val.pres.num i.val.pres.den ∧
      spaBasicOpen Ap k.val.pres.num k.val.pres.den ≤
        spaBasicOpen Ap j.val.pres.num j.val.pres.den := by
  refine ⟨⟨i.val.commonRefinement j.val, ?_⟩, ?_, ?_⟩
  · rw [PresentationIndex.commonRefinement_pres, spaBasicOpen_commonRefinement]
    exact ⟨i.property, j.property⟩
  · rw [PresentationIndex.commonRefinement_pres, spaBasicOpen_commonRefinement]
    exact inf_le_left
  · rw [PresentationIndex.commonRefinement_pres, spaBasicOpen_commonRefinement]
    exact inf_le_right

variable {B : Type} [CommRing B]

/-- Compatible maps on rational neighbourhoods induce a map on the stalk. -/
theorem glue_chart (e : ∀ i : Chart P x, Section i.val.pres →+* B)
    (he : ∀ (i j : Chart P x) (h : spaBasicOpen Ap j.val.pres.num j.val.pres.den ≤
      spaBasicOpen Ap i.val.pres.num i.val.pres.den) (a : Section i.val.pres),
      e j (res hAp h a) = e i a) :
    ∃ f : Stalk P x →+* B, ∀ i : Chart P x, ∀ a, f (germ hAp i a) = e i a := by
  refine glue (germ hAp) e ?_ ?_ ?_
  · intro y
    obtain ⟨p, hp, hx, a, ha⟩ := exists_presentationLimitRationalGerm_eq hAp x y
    exact ⟨⟨⟨p, hp, le_top⟩, hx⟩, a, ha⟩
  · intro i j
    obtain ⟨k, hi, hj⟩ := common_chart i j
    exact ⟨k, res hAp hi, res hAp hj, germ_res hAp hi, germ_res hAp hj, he i k hi, he j k hj⟩
  · intro i a ha
    obtain ⟨p, hp, hx, h, hz⟩ := exists_map_homOfRationalSubsetSubset_eq_zero hAp ha
    let j : Chart P x := ⟨⟨p, hp, le_top⟩, hx⟩
    rw [← he i j h, show res hAp h a = 0 from hz, map_zero]

variable [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T2Space B]

/-- Sufficient conditions for evaluating germs at a point, allowing
a complete target with nilpotents. -/
structure Evaluator (x : spa Ap) (B : Type) [CommRing B] [UniformSpace B] where
  f : A →+* B
  cont : Continuous f
  unit : ∀ s, x.val.valuation s ≠ 0 → IsUnit (f s)
  bounded : ∀ t s (hs : x.val.valuation s ≠ 0), x.val.valuation t ≤ x.val.valuation s →
    IsPowerBounded (f t * ↑(unit s hs).unit⁻¹)

namespace Evaluator

omit hAp in
theorem extend_unique (v : Evaluator x B) (p : Presentation P)
    (hx : x ∈ spaBasicOpen Ap p.num p.den) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    ∃! g : UniformSpace.Completion (Localization.Away p.den) →+* B, Continuous g ∧
      g.comp (toCompletionLoc P p.num p.den _ p.hasDenominatorPower) = v.f := by
  obtain ⟨_, hmem, hne⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hx)
  have hd : x.val.valuation p.den ≠ 0 :=
    fun h => hne ((valuation_le_iff _ _ _).mp (by rw [h, map_zero]))
  exact existsUnique_continuous_ringHom_completion_locTopology P p.num p.den _
    p.hasDenominatorPower v.cont.continuousAt (v.unit _ hd) fun a ha =>
      v.bounded a p.den hd ((valuation_le_iff _ _ _).mpr (hmem a ha))

/-- The unique extension to a rational neighbourhood. -/
def onChart (v : Evaluator x B) (p : Presentation P)
    (hx : x ∈ spaBasicOpen Ap p.num p.den) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    UniformSpace.Completion (Localization.Away p.den) →+* B :=
  (v.extend_unique p hx).choose

def onSection (v : Evaluator x B) (i : Chart P x) : Section i.val.pres →+* B :=
  (v.onChart i.val.pres i.property).comp (i.val.pres.completionLocObjCommRingCatIso.hom.hom)

theorem onSection_res (v : Evaluator x B) (i j : Chart P x)
    (h : spaBasicOpen Ap j.val.pres.num j.val.pres.den ≤
      spaBasicOpen Ap i.val.pres.num i.val.pres.den) (a : Section i.val.pres) :
    v.onSection j (res hAp h a) = v.onSection i a := by
  let p := i.val.pres
  let q := j.val.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have hsub := spaBasicOpen_le_spaBasicOpen_iff.mp h
  let r := ringHomOfRationalSubsetSubset P Ap hAp p.num p.den _ p.hasDenominatorPower
    q.num q.den _ q.hasDenominatorPower hsub
  have he : (v.onChart q j.property).comp r = v.onChart p i.property := by
    apply (v.extend_unique p i.property).choose_spec.2
    refine ⟨(v.extend_unique q j.property).choose_spec.1.1.comp
      (continuous_ringHomOfRationalSubsetSubset P Ap hAp _ _ _ _ _ _ _ _ hsub), ?_⟩
    rw [RingHom.comp_assoc, show r.comp _ = _ from
      ringHomOfRationalSubsetSubset_comp_toCompletionLoc P Ap hAp _ _ _ _ _ _ _ _ hsub]
    exact (v.extend_unique q j.property).choose_spec.1.2
  rw [onSection, onSection, RingHom.comp_apply, RingHom.comp_apply, res,
    ← CommRingCat.comp_apply,
    map_homOfRationalSubsetSubset_comp_completionLocObjCommRingCatIso_hom hAp hsub,
    CommRingCat.comp_apply, CommRingCat.ofHom_apply]
  exact DFunLike.congr_fun he _

theorem exists_stalk (P : PairOfDefinition A)
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) (v : Evaluator x B) :
    ∃ f : Stalk P x →+* B, ∀ i : Chart P x, ∀ a, f (germ hAp i a) = v.onSection i a :=
  glue_chart hAp v.onSection (v.onSection_res hAp)

end Evaluator

end
end ScottishThirty
