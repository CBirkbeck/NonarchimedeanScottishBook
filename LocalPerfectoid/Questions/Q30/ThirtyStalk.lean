module

public import LocalPerfectoid.Questions.Q30.ThirtyEvaluation
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction

/-!
# Detecting nonnoetherian stalks by limits on rational charts

If the successive differences of a sequence on the base are products
of powers of a single ratio with a null sequence, it gives a germ at any
point where this ratio has value at most one. A family of such germs
separated by continuous evaluations detects a nonnoetherian stalk.
-/

@[expose] public section
namespace ScottishThirty

open CategoryTheory TauCeti TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Huber.PairOfDefinition
open Filter Topology
noncomputable section

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Ap : Subring A} {x : spa Ap}

omit [IsTopologicalRing A] in
theorem presentation_le_one (P : PairOfDefinition A) {u : A} (hu : x.val.valuation u ≤ 1) :
    ∃ i : Chart P x, i.val.pres.den = 1 ∧ u ∈ i.val.pres.num := by
  classical
  let p : Presentation P :=
    ⟨{u, 1}, 1, hasDenominatorPower_denom_one P _ _⟩
  have h1 : (1 : A) ∈ p.num := by simp [p]
  have hop : IsOpen (Ideal.span (p.num : Set A) : Set A) := by
    rw [(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span h1)]
    exact isOpen_univ
  have hx : x ∈ spaBasicOpen Ap p.num p.den := by
    refine mem_spaBasicOpen.mpr ((mem_rationalSubset_iff _ _ _ _).mpr ⟨x.property, ?_, ?_⟩)
    · intro a ha
      apply (valuation_le_iff _ _ _).mp
      simp only [p, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simpa [p] using hu
      · exact le_rfl
    · rw [← valuation_le_iff]
      simp [p]
  exact ⟨⟨⟨p, hop, le_top⟩, hx⟩, rfl, by simp [p]⟩

theorem chart_limit (p : Presentation P) (hp : p.den = 1)
    {u : A} (hu : u ∈ p.num) (z h : ℕ → A) (hh : Tendsto h atTop (𝓝 0))
    (hz : ∀ n, z (n+1) - z n = h n * u^n) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    ∃ y, Tendsto (fun n => toCompletionLoc P p.num p.den _ p.hasDenominatorPower (z n))
      atTop (𝓝 y) := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower
  let ρ := toCompletionLoc P p.num p.den _ p.hasDenominatorPower
  have hu' : IsPowerBounded (ρ u) := by
    have h1 : IsUnit (ρ 1) := isUnit_one.map ρ
    have hpb := isPowerBounded_toCompletionLoc_mul_unit_inv P p.num p.den _
      p.hasDenominatorPower (a := 1) (r := 1) (by rw [hp, mul_one]) h1 (t := u)
      (by rw [mul_one]; exact hu)
    have he : h1.unit = 1 := Units.ext (map_one ρ)
    rw [he, inv_one, Units.val_one, mul_one] at hpb
    exact hpb
  have hlim : Tendsto (fun n => ρ (h n)) atTop (𝓝 0) := by
    rw [← map_zero ρ]
    exact (continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower).continuousAt.tendsto.comp hh
  apply cauchySeq_tendsto_of_complete
  apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
  change Tendsto (fun n => ρ (z (n + 1)) - ρ (z n)) atTop (𝓝 0)
  simp_rw [← map_sub, hz, map_mul, map_pow]
  exact (isPowerBounded_iff.mp hu').tendsto_mul hlim
    (Filter.Eventually.of_forall fun n => ⟨n, rfl⟩)

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [NonarchimedeanRing B] [CompleteSpace B] [T2Space B]

theorem eval_limit (i : Chart P x)
    {u : A} (hi : i.val.pres.den = 1) (hu : u ∈ i.val.pres.num)
    (z h : ℕ → A) (hh : Tendsto h atTop (𝓝 0))
    (hz : ∀ n, z (n+1) - z n = h n * u^n) :
    ∃ a : Section i.val.pres, ∀ v : Evaluator x B,
      Tendsto (fun n => v.f (z n)) atTop (𝓝 (v.onSection i a)) := by
  let p := i.val.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  obtain ⟨y, hy⟩ := chart_limit p hi hu z h hh hz
  refine ⟨p.completionLocObjCommRingCatIso.inv.hom y, fun v => ?_⟩
  have he : v.onSection i (p.completionLocObjCommRingCatIso.inv.hom y) =
      v.onChart p i.property y := by
    rw [Evaluator.onSection, RingHom.comp_apply, Iso.inv_hom_id_apply]
  rw [he]
  have hf := (v.extend_unique p i.property).choose_spec.1
  rw [← hf.2]
  exact hf.1.continuousAt.tendsto.comp hy

/-- If each germ in a sequence has nonzero evaluation under its corresponding
map, while the later maps all kill it, the stalk is not noetherian. -/
theorem nonnoetherian_stalk (P : PairOfDefinition A)
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    (v : ℕ → Evaluator x B)
    (u : ℕ → A) (hu : ∀ i, x.val.valuation (u i) ≤ 1)
    (z h : ℕ → ℕ → A) (hh : ∀ i, Tendsto (h i) atTop (𝓝 0))
    (hz : ∀ i n, z i (n+1) - z i n = h i n * (u i)^n)
    (hne : ∀ i, ¬Tendsto (fun n => (v i).f (z i n)) atTop (𝓝 0))
    (hzero : ∀ i j, i < j → Tendsto (fun n => (v j).f (z i n)) atTop (𝓝 0)) :
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk x) := by
  choose f hf using fun j => (v j).exists_stalk P hAp
  choose c hc hc' using fun i => presentation_le_one P (hu i)
  choose a ha using fun i => eval_limit (B := B) (c i) (hc i) (hc' i) (z i) (h i) (hh i) (hz i)
  refine not_noetherian_of_detect f (fun i => germ hAp (c i) (a i)) ?_ ?_
  · intro i
    rw [hf]
    intro hi
    exact hne i (by rw [← hi]; exact ha i (v i))
  · intro i j hij
    rw [hf]
    exact tendsto_nhds_unique (ha i (v j)) (hzero i j hij)

end
end ScottishThirty
