module
public import LocalPerfectoid.Questions.Q25.ModelRatios

/-! # Residue density under local scalar approximation -/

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

/-- A scalar approximant on an arbitrary receiving neighbourhood
can be replaced at a point by a fraction from the same stage. -/
theorem replace_scalar (y : spa S.plus) (hy : y ∈ U) (b : B)
    (z : Sections P V) (ht : IsTopologicallyNilpotent
      (coeff S Q U b - pull S hs Q hQ P φ hc hp h z)) :
    ∃ u v : A, y.val.valuation (b * φ v - φ u) < y.val.valuation (φ v) := by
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
  have hne : {c : Sections P W | w.valuation (ι b - (j c) ^ 1) < 1}.Nonempty := by
    refine ⟨s, ?_⟩
    have h' : IsTopologicallyNilpotent (ι b - j s) := by
      rw [hs', show ι b = d (coeff S Q U b) from (restrict_coeff S Q h₁ _).symm, ← map_sub]
      exact ht.map (presentationLimitMap (P := Q) h₁).hom.property
    change w.valuation (ι b - (j s) ^ 1) < 1
    rw [pow_one]
    exact ((isContinuous_def _).mp hw).lt_one_of_isTopologicallyNilpotent h'
  obtain ⟨c, hc', k, u, hu'⟩ := hd.inter_open_nonempty _
    (strict_open w hw j (pull_cont S hs Q hQ P φ hc hp h₂) (ι b) 1) hne
  change w.valuation (ι b - (j c) ^ 1) < 1 at hc'
  rw [pow_one] at hc'
  let v := p.den ^ k
  have hv : IsUnit (ι (φ v)) := by rw [← hι]; unfold v; rw [map_pow]; exact (hu.pow k).map j
  have he : j c * ι (φ v) = ι (φ u) := by
    rw [← hι, ← map_mul, show scalar P W v = scalar P W p.den ^ k from map_pow _ _ _, hu', hι]
  have hpos := pos_of_ne_zero (hv.map w.valuation).ne_zero
  refine ⟨u, v, ?_⟩
  apply (strict_pullback ι hwy _ _).mp
  rw [map_sub, map_mul, ← he, ← sub_mul, map_mul]
  exact mul_lt_of_lt_one_left hpos hc'

section Tower

variable (P' : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hvc : ∀ n, Continuous (v n))
    (hvp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

local notation "G" => residueFieldCompletionMap

theorem scalar_error (hl : LocallyApproximable S hs Q hQ P' v hvc hvp)
    (y : spa S.plus) (b : B) :
    ∃ z ∈ ratioField (fun i ↦ (G y.val).comp (v i)),
      Valued.v (G y.val b - z) < 1 := by
  obtain ⟨n, U, V, h, z, hy, ht⟩ := approximate_power S hs Q hQ P' v hvc hvp hl y b 1
  rw [pow_one, pow_one] at ht
  obtain ⟨a, c, hh⟩ := replace_scalar S hs Q hQ (P' n) (v n) (hvc n) (hvp n) h y hy b z ht
  let g := G y.val
  rw [← valued_residueFieldCompletionMap, ← valued_residueFieldCompletionMap, map_sub,
    map_mul] at hh
  have hc' : 0 < Valued.v (g (v n c)) := lt_of_le_of_lt zero_le hh
  have hc₀ : g (v n c) ≠ 0 := (Valued.v.pos_iff).mp hc'
  refine ⟨_, div_mem (level_mem _ n a) (level_mem _ n c), ?_⟩
  change Valued.v (g b - g (v n a) / g (v n c)) < 1
  apply (mul_lt_mul_iff_left₀ hc').mp
  rw [one_mul, ← map_mul, sub_mul, div_mul_cancel₀ _ hc₀]
  exact hh

/-- Local scalar approximation already implies that the finite-stage
residue fields have dense union in the completed residue field on the
specified affinoid. This works for all ranks, without perfectoidness. -/
theorem dense_levels (hl : LocallyApproximable S hs Q hQ P' v hvc hvp)
    (y : spa S.plus) :
    Dense (ratioField (fun i ↦ (G y.val).comp (v i)) :
      Set (residueFieldValuation y.val).Completion) := by
  let H := (residueFieldValuation y.val).Completion
  let g := G y.val
  have hg : Continuous g := continuous_residueFieldCompletionMap
    ((mem_spa_iff _ _).mp y.property).1
  let T := ratioField (fun i ↦ g.comp (v i))
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let t := v 0 π
  have ht : IsPseudoUniformizer t := hπ.map (hvc 0)
  have ht' : IsTopologicallyNilpotent (g t) := ht.isTopologicallyNilpotent.map hg
  have hscalar (b : B) : g b ∈ T.topologicalClosure := by
    change g b ∈ closure (T : Set H)
    rw [mem_closure_iff]
    intro O ho hb
    have h₀ : (fun x ↦ g b - x) ⁻¹' O ∈ 𝓝 (0 : H) :=
      (ho.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa using hb)
    obtain ⟨n, hn⟩ := (isBounded_valuationSubring H).exists_pow_mul_subset ht' h₀
    obtain ⟨d, hd⟩ := (show t ^ n ∣ b from (ht.isUnit.pow n).dvd)
    obtain ⟨z, hz, hz'⟩ := scalar_error S hs Q hQ P' v hvc hvp hl y d
    refine ⟨g t ^ n * z, ?_, mul_mem (pow_mem (show g t ∈ T from level_mem _ 0 π) n) hz⟩
    have hm : g d - z ∈ (Valued.v (R := H)).valuationSubring :=
      ((Valued.v (R := H)).mem_valuationSubring_iff _).mpr hz'.le
    have h := hn ⟨_, Set.mem_singleton _, _, hm, rfl⟩
    change g b - g t ^ n * (g d - z) ∈ O at h
    rwa [mul_sub, ← map_pow, ← map_mul, ← hd, sub_sub_cancel, map_pow] at h
  intro x
  apply closure_minimal _ isClosed_closure (dense_ratios y.val x)
  rintro _ ⟨b, c, -, rfl⟩
  exact div_mem (hscalar b) (hscalar c)

end Tower

end ScottishTwentyFive.Eventual.Model
end
