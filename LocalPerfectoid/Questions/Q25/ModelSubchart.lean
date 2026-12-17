module
public import LocalPerfectoid.Questions.Q25.ModelLocal

/-! # Fraction approximation on arbitrary receiving neighbourhoods -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

open TauCeti.Huber.PairOfDefinition

open CategoryTheory Topology TopologicalSpace UniformSpace
open TauCeti.Huber.PairOfDefinition
open ScottishTwentyOne.Tilde

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (P : PairOfDefinition A)

variable (φ : A →+* B) (hc : Continuous φ)
    (hp : ∀ a ∈ powerBoundedSubring A, φ a ∈ S.plus)
    {V : Opens (Space A)} {U : Opens (spa S.plus)}
    (h : U ≤ (Opens.map (spaComapTopHom φ hc hp)).obj V)

/-- A finite-stage pullback on an arbitrary open can be replaced by
a fraction at a single point. The test may be an approximation to
an arbitrary power of a prescribed scalar. -/
theorem replace_local (y : spa S.plus) (hy : y ∈ U) (a : A) (b : B) (m : ℕ)
    (z : Sections P V) (hb : y.val.valuation (φ a - b ^ m) < 1)
    (ht : IsTopologicallyNilpotent
      (coeff S Q U (b ^ m) - (pull S hs Q hQ P φ hc hp h z) ^ m)) :
    ∃ u v : A, (ValuationSpectrum.comap φ y.val).valuation (a * v ^ m - u ^ m) <
      (ValuationSpectrum.comap φ y.val).valuation (v ^ m) := by
  let F := spaComapTopHom φ hc hp
  obtain ⟨p, hp', hy', hle⟩ := exists_presentation_mem_spaBasicOpen_le P (show F y ∈ V from h hy)
  let W := spaBasicOpen (powerBoundedSubring A) p.num p.den
  obtain ⟨q, hq, hyq, hU⟩ := exists_presentation_mem_spaBasicOpen_le Q
    (show y ∈ U ⊓ (Opens.map F).obj W from ⟨hy, hy'⟩)
  let U' := spaBasicOpen S.plus q.num q.den
  have h₁ : U' ≤ U := hU.trans inf_le_left
  have h₂ : U' ≤ (Opens.map F).obj W := hU.trans inf_le_right
  obtain ⟨w, hw, hwy⟩ := section_point S Q hQ q hq y hyq
  let j := pull S hs Q hQ P φ hc hp h₂
  let ι := coeff S Q U'
  let s := (presentationLimitMap (P := P) hle).hom.val z
  let d := (presentationLimitMap (P := Q) h₁).hom.val
  have hs' : j s = d (pull S hs Q hQ P φ hc hp h z) := by
    let t := presentationLimitComap (P := P) (P' := Q) φ hc hp
      S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ)
    have hnat : presentationLimitMap hle ≫ t W ≫ presentationLimitMap h₂ =
        (t V ≫ presentationLimitMap h) ≫ presentationLimitMap h₁ := by
      unfold t
      rw [presentationLimitMap_comp_presentationLimitComap_assoc, presentationLimitMap_comp,
        Category.assoc, presentationLimitMap_comp]
    exact congrArg (fun f ↦ f.hom.val z) hnat
  have hι (a : A) : j (scalar P W a) = ι (φ a) :=
    pull_scalar S hs Q hQ P φ hc hp h₂ a
  obtain ⟨hu, hd⟩ := fractions P p.num p.den hp'
  have hne : {c : Sections P W | w.valuation (ι (φ a) - (j c) ^ m) < 1}.Nonempty := by
    refine ⟨s, ?_⟩
    have h' : IsTopologicallyNilpotent (ι (b ^ m) - (j s) ^ m) := by
      rw [hs', show ι (b ^ m) = d (coeff S Q U (b ^ m)) from (restrict_coeff S Q h₁ _).symm,
        ← map_pow, ← map_sub]
      exact ht.map (presentationLimitMap (P := Q) h₁).hom.property
    change w.valuation (ι (φ a) - (j s) ^ m) < 1
    rw [← sub_add_sub_cancel (ι (φ a)) (ι (b ^ m)) ((j s) ^ m)]
    rw [← map_sub]
    exact w.valuation.map_add_lt ((valuation_map_lt_one_iff hwy _).mpr hb)
      (((isContinuous_def _).mp hw).lt_one_of_isTopologicallyNilpotent h')
  obtain ⟨c, hc', k, u, hu'⟩ := hd.inter_open_nonempty _
    (strict_open w hw j (pull_cont S hs Q hQ P φ hc hp h₂) (ι (φ a)) m) hne
  change w.valuation (ι (φ a) - (j c) ^ m) < 1 at hc'
  let v := p.den ^ k
  have hv : IsUnit (ι (φ v)) := by rw [← hι]; unfold v; rw [map_pow]; exact (hu.pow k).map j
  have he : j c * ι (φ v) = ι (φ u) := by
    rw [← hι, ← map_mul, show scalar P W v = scalar P W p.den ^ k from map_pow _ _ _, hu', hι]
  have hpos : 0 < w.valuation (ι (φ v)) ^ m := pow_pos
    (pos_of_ne_zero (hv.map w.valuation).ne_zero) _
  refine ⟨u, v, ?_⟩
  apply (strict_pullback (ι.comp φ) (by rw [← ValuationSpectrum.comap_comap, hwy]) _ _).mp
  simp only [RingHom.comp_apply, map_sub, map_mul, map_pow]
  rw [← he, mul_pow, ← sub_mul, map_mul, map_pow]
  exact mul_lt_of_lt_one_left hpos hc'

end ScottishTwentyFive.Eventual.Model
end
