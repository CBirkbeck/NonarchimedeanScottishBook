module
public import LocalPerfectoid.Questions.Q25.TwentyFiveMain
public import LocalPerfectoid.Questions.Q25.TwentyFiveSpa
public import LocalPerfectoid.Shared.PerfectoidStable
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform

/-!
# Problem 25 for affinoid tilde-limits with dense global sections

An arbitrary perfectoid Huber pair is allowed on the limit side. In the
necessity argument the constant Gauss path forces every projection to
reflect power-boundedness. In the sufficiency argument the completed
direct limit supplies an affinoid model with full plus ring.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open scoped NNReal

variable {A : Type} [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] (f : A →+* A)

/-- The affinoid version of a perfectoid tilde-limit. The underlying
homeomorphism is required to be induced by the same maps of Huber pairs
whose images are jointly dense in the complete ring of global sections. -/
def AffinoidLimit (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (ι : ℕ → A →+* B),
      IsPerfectoidTateRing p B ∧ IsSheafyForEveryPresentation S.plus ∧
      (∀ i, Continuous (ι i)) ∧
      (∀ i a, a ∈ powerBoundedSubring A → ι i a ∈ S.plus) ∧
      (∀ i x, ι (i + 1) (f x) = ι i x) ∧ Dense (⋃ i, Set.range (ι i)) ∧
      ∃ e : spa S.plus ≃ₜ Isometric.compatible f,
        ∀ x i, ((e x).val i).val = comap (ι i) x.val

namespace Isometric

private def normVal (A : Type) [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] : Valuation A ℝ≥0 where
  toFun := (‖·‖₊)
  map_zero' := nnNorm_zero
  map_one' := nnNorm_one
  map_mul' := nnNorm_mul
  map_add_le_max' := IsUltrametricDist.nnNorm_add_le_max

private theorem integral_norm (x : A) : x ∈ powerBoundedSubring A ↔ ‖x‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  rw [mem_powerBoundedSubring, ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n)]

private def gauss (A : Type) [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] : spa (powerBoundedSubring A) :=
  ⟨ofValuation (normVal A), (mem_spa_iff _ _).mpr ⟨
    (isContinuous_ofValuation_iff _).mpr (Valuation.isContinuous_def.mpr
      (fun b ↦ isOpen_lt (continuous_nnNorm (E := A)) (continuous_const (y := ‖b‖₊)))),
    fun a ha ↦ by
      rw [vle_ofValuation, map_one]
      change ‖a‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact (integral_norm a).mp ha⟩⟩

private theorem gauss_le (x y : A) :
    (gauss A).val.toValuativeRel.vle x y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [gauss, Subtype.coe_mk, vle_ofValuation]
  exact NNReal.coe_le_coe.symm

variable (h : ∀ x, ‖f x‖ = ‖x‖) (p : ℕ) [Fact p.Prime]

private def gaussPath : compatible f := by
  refine ⟨fun _ ↦ gauss A, fun i j hij ↦ ValuationSpectrum.ext' fun x y ↦ ?_⟩
  have hn (a : A) : ‖step f i j hij a‖ = ‖a‖ := by
    unfold step
    generalize j - i = n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (h _).trans ih
  rw [comap_vle, gauss_le, gauss_le, hn, hn]

include h in
theorem presentation_of_affinoidLimit (H : AffinoidLimit f p) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (ι : ℕ → A →+* B), IsPerfectoidTateRing p B ∧ Presentation (integral f h) ι := by
  obtain ⟨B, _, _, _, _, _, _, _, S, ι, hB, _, hc, _, ht, hd, e, he⟩ := H
  refine ⟨B, _, _, _, _, _, _, _, ι, hB, hc, ?_, fun i a ↦ ht i a, hd⟩
  intro i a
  constructor
  · intro hm
    obtain ⟨z, hz⟩ := e.surjective (gaussPath f h)
    have hv : (gauss A).val = comap (ι i) z.val := by
      rw [← he, hz]; rfl
    rw [integral_norm]
    by_contra! hbig
    obtain ⟨t, ht⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    have : Nontrivial A := ⟨1, 0, fun h0 ↦ by simpa using congrArg norm h0⟩
    have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr ht.isUnit.ne_zero
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖t‖) hbig
    have hi := ((mem_powerBoundedSubring.mp hm).pow n).isTopologicallyNilpotent_mul
      (ht.map (hc i)).isTopologicallyNilpotent
    have hle : ‖a ^ n * t‖ ≤ ‖(1 : A)‖ := by
      rw [← gauss_le, hv, comap_vle, map_one, map_mul, map_pow]
      exact ((mem_spa_iff _ _).mp z.property).2 _
        (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hi)
    rw [norm_mul, norm_pow, norm_one] at hle
    exact hn.not_ge ((le_div_iff₀ ht0).mpr hle)
  · intro hm
    exact mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp hm).map_of_isTateRing (hc i).continuousAt)

theorem affinoidLimit_of_perfectoid (hb : IsPerfectoidTateRing p (Limit f h)) :
    AffinoidLimit f p := by
  let S := Pair.powerBounded (Limit f h)
  have hs := LocalPerfectoid.ScottishBook.Step.stable p (Limit f h)
  have hsh := (isSheafyRing_of_isStablyUniform (A := Limit f h)).isSheafyForEveryPresentation
    S.isRingOfIntegralElements
  have H := presentation f h
  refine ⟨Limit f h, _, _, _, _, _, _, _, S, inclusion f h, hb, hsh, H.continuous,
    ?_, ?_, H.dense, ?_⟩
  · intro i a ha
    rw [show S.plus = powerBoundedSubring (Limit f h) from Pair.powerBounded_plus]
    exact (H.integral i a).mpr ha
  · intro i a
    exact congrArg (UniformSpace.Completion.coeRingHom : Colim f h →+* Limit f h)
      (adjacent f h i a)
  · change ∃ e : spa S.plus ≃ₜ compatible f, _
    rw [show S.plus = powerBoundedSubring (Limit f h) from Pair.powerBounded_plus]
    exact spa_limit f h

/-- A finite-stage criterion for isometric towers with multiplicative norm.
The precision is fixed in advance, while the iterate can depend on the input. -/
theorem affinoidLimit_iff (w : powerBoundedSubring A)
    (hu : IsPseudoUniformizer (w : A)) (hw : f (w : A) = (w : A))
    (hd : w ^ p ∣ (p : powerBoundedSubring A)) :
    AffinoidLimit f p ↔
      ∀ a, ∃ n : ℕ, ∃ b, w ^ p ∣ (integral f h ^ n) a - b ^ p := by
  have hw' : integral f h w = w := Subtype.ext hw
  constructor
  · intro H
    obtain ⟨B, _, _, _, _, _, _, _, ι, hB, P⟩ := presentation_of_affinoidLimit f h p H
    have := IsPerfectoidTateRing.isUniform p (R := B)
    exact (P.perfectoid_iff p w hu hw' hd).mp hB
  · intro H
    exact affinoidLimit_of_perfectoid f h p
      (((presentation f h).perfectoid_iff p w hu hw' hd).mpr H)

end Isometric
namespace Disc

variable {I K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype I]
    (F : ↥(Tate I K) →ₐ[K] ↥(Tate I K)) (hfin : F.Finite) (hflat : F.toRingHom.Flat)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local instance : IsTateRing (Tate I K) := IsTateRing.of_normedAlgebra K _

/-- An affinoid perfectoid tilde-limit with global density exists exactly
when every entry of the reduced d-th iterate's Jacobian vanishes. -/
theorem problem25_affinoid :
    AffinoidLimit F.toRingHom p ↔
    ∀ a i : I, MvPolynomial.pderiv i
      (((specialFibre F hfin hflat).toRingHom ^ Fintype.card I) (MvPolynomial.X a)) = 0 := by
  constructor
  · intro H
    obtain ⟨B, _, _, _, _, _, _, _, ι, hB, P⟩ :=
      Isometric.presentation_of_affinoidLimit _ (norm_eq F hfin hflat) p H
    have := IsPerfectoidTateRing.isUniform p (R := B)
    exact (jacobian_iff p (onIntegral F hfin hflat) (onIntegral_constant F hfin hflat) P).mp hB
  · intro h
    exact Isometric.affinoidLimit_of_perfectoid _ (norm_eq F hfin hflat) p
      ((problem25_polydisc F hfin hflat p).mpr h)

end Disc
end ScottishTwentyFive
