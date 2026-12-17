module
public import LocalPerfectoid.Questions.Q25.Necessary
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-! # Affinoid tilde-limits without multiplicative norms or a single Gauss point -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Affinoid
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Function Topology ScottishEighteen ScottishTwentyOne.Tilde
open scoped Pointwise

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsReduced A] [IsTateRing A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    (p : ℕ) [hp : Fact p.Prime]

local notation "t" => step f.toRingHom
local notation "e" => embedding hA f hf hi
variable {π : A} (hπ : IsPseudoUniformizer π)

local notation "ι" => Analytic.inclusion (A := fun _ ↦ A) t e hπ

/-- Use the same space of paths as in the polydisc statement. -/
theorem paths :
    ∃ E : Space (Limit hA f hf hi hπ) ≃ₜ Isometric.compatible f.toRingHom,
    ∀ x i, ((E x).val i).val = comap (ι i) x.val := by
  obtain ⟨⟨F, hF⟩, _⟩ := comparison hA f hf hi hπ
  have H : Compatible (D := fun _ ↦ A) t (fun i j h ↦ (e i j h).continuous) =
      Isometric.compatible f.toRingHom := by
    ext w
    constructor
    · intro h i j hij
      simpa only [pull, spaComap_val] using congrArg Subtype.val (h i j hij)
    · intro h i j hij
      apply Subtype.ext
      rw [pull, spaComap_val]
      exact h i j hij
  refine ⟨F.trans (Homeomorph.setCongr H), fun x i ↦ ?_⟩
  change ((F x).val i).val = _
  rw [hF, pull, spaComap_val]

include hπ hf hi in
/-- The homeomorphism on paths forces reflection of boundedness. -/
theorem of_paths (H : AffinoidLimit f.toRingHom p) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (g : ℕ → A →+* B), IsPerfectoidTateRing p B ∧ Presentation (f.powerBoundedMap hA hA) g := by
  obtain ⟨B, _, _, _, _, _, _, _, S, g, hB, _, hc, _, ht, hd, E, hE⟩ := H
  have := hA.isUniform
  have P := presentation hA f hf hi hπ
  obtain ⟨F, hF⟩ := paths hA f hf hi hπ
  refine ⟨B, _, _, _, _, _, _, _, g, hB, hc, ?_, fun i a ↦ ?_, hd⟩
  · intro i a
    refine ⟨fun ha ↦ (P.integral i a).mp ?_, plus (hc i) a⟩
    rw [mem_powerBoundedSubring, isPowerBounded_iff]
    let u := hπ.map (P.continuous i)
    refine ((isBounded_singleton (↑u.isUnit.unit⁻¹ : Limit hA f hf hi hπ)).mul
      IsUniform.isBounded_powerBoundedSubring).subset ?_
    rintro _ ⟨n, rfl⟩
    have hm : ι i π * (ι i a) ^ n ∈ powerBoundedSubring (Limit hA f hf hi hπ) := by
      rw [← map_pow, ← map_mul]
      apply mem_of_forall_vle_one (isOpen_powerBoundedSubring _)
      intro v hv
      obtain ⟨z, hz⟩ := E.surjective (F ⟨v, hv⟩)
      have he : comap (ι i) v = comap (g i) z.val := by rw [← hE, hz, hF]
      have hz' := (mem_spa_iff _ _).mp z.property
      have hsmall := ((mem_powerBoundedSubring.mp ha).pow n).isTopologicallyNilpotent_mul
        (hπ.map (hc i)).isTopologicallyNilpotent
      have hval := hz'.2 _ (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hsmall)
      rw [mul_comm, ← map_pow, ← map_mul] at hval
      rw [← map_one (ι i), ← comap_vle, he, comap_vle, map_one]
      exact hval
    exact ⟨_, Set.mem_singleton _, _, hm, by simp only [← mul_assoc, u.isUnit.val_inv_mul, one_mul]⟩
  · rw [AlgHom.coe_powerBoundedMap]
    exact ht i a

theorem realizes (H : IsPerfectoidTateRing p (Limit hA f hf hi hπ)) :
    AffinoidLimit f.toRingHom p := by
  let S := Pair.powerBounded (Limit hA f hf hi hπ)
  have hs := LocalPerfectoid.ScottishBook.Step.stable p (Limit hA f hf hi hπ)
  have hsh := (isSheafyRing_of_isStablyUniform
    (A := Limit hA f hf hi hπ)).isSheafyForEveryPresentation
    S.isRingOfIntegralElements
  have P := presentation hA f hf hi hπ
  refine ⟨_, _, _, _, _, _, _, _, S, ι, H, hsh, P.continuous, ?_, ?_, P.dense, ?_⟩
  · intro i a ha
    rw [show S.plus = _ from Pair.powerBounded_plus]
    exact (P.integral i a).mpr ha
  · intro i a
    have h := DFunLike.congr_fun
      (Analytic.compatible (A := fun _ ↦ A) t e hπ i (i + 1) (Nat.le_succ _)) a
    rw [RingHom.comp_apply, step, Nat.add_sub_cancel_left, pow_one] at h
    exact h
  · change ∃ E : spa S.plus ≃ₜ Isometric.compatible f.toRingHom, _
    rw [show S.plus = _ from Pair.powerBounded_plus]
    exact paths hA f hf hi hπ

include hf hi in
/-- No distinguished presentation is needed for the fixed-precision test.
Both the iterate and the approximate root may depend on the input. -/
theorem affinoid_iff_precision (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))
    (hf₀ : f (w : A) = (w : A)) (hd : w ^ p ∣ (p : powerBoundedSubring A)) :
    AffinoidLimit f.toRingHom p ↔
      ∀ a, ∃ n : ℕ, ∃ b, w ^ p ∣ (f.powerBoundedMap hA hA ^ n) a - b ^ p := by
  have hw' : f.powerBoundedMap hA hA w = w :=
    Subtype.ext ((f.coe_powerBoundedMap hA hA w).trans hf₀)
  have := hA.isUniform
  constructor
  · intro H
    obtain ⟨B, _, _, _, _, _, _, _, g, hB, P⟩ := of_paths hA f hf hi p hw H
    have := IsPerfectoidTateRing.isUniform p (R := B)
    exact (P.perfectoid_iff p w hw hw' hd).mp hB
  · intro H
    exact realizes hA f hf hi p hw
      (((presentation hA f hf hi hw).perfectoid_iff p w hw hw' hd).mpr H)

variable [IsPerfectoidField p K]

/-- In particular the fixed-precision condition is equivalent to
perfectoidness of the canonical separated completion. -/
theorem affinoid_iff_limit :
    AffinoidLimit f.toRingHom p ↔ IsPerfectoidTateRing p (Limit hA f hf hi hπ) := by
  have := hA.isUniform
  obtain ⟨v, hv, hd, _, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := K) (p := p)
  let C := (Algebra.ofId K A).powerBoundedMap isAffinoidAlgebra_self hA
  let w := C v
  have hw : IsPseudoUniformizer (w : A) := by
    rw [show (w : A) = algebraMap K A v.val from
      (Algebra.ofId K A).coe_powerBoundedMap isAffinoidAlgebra_self hA v]
    exact hv.map (continuous_algebraMap K A)
  have he : f (w : A) = (w : A) := by
    simp only [w, C, AlgHom.coe_powerBoundedMap, Algebra.ofId_apply, AlgHom.commutes]
  have hdiv : w ^ p ∣ (p : powerBoundedSubring A) := by
    simpa only [map_pow, map_natCast] using map_dvd C hd
  exact (affinoid_iff_precision hA f hf hi p w hw he hdiv).trans
    ((presentation hA f hf hi hπ).perfectoid_iff p w hw
      (Subtype.ext ((f.coe_powerBoundedMap hA hA w).trans he)) hdiv).symm

variable [Nontrivial A]

include hi hf in
theorem necessary_affinoid (H : AffinoidLimit f.toRingHom p) : Condition hA f p := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨B, _, _, _, _, _, _, _, g, hB, P⟩ := of_paths hA f hf hi p hπ H
  exact of_presentation hA f hf hi p P hB

include hi hf in
theorem affinoid_iff {I : Type} [Fintype I] (q : ↥(Disc.Tate I K) →ₐ[K] A)
    (hq : Surjective (q.powerBoundedMap (isAffinoidAlgebra_tate (K := K) (σ := I)) hA)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  exact ⟨necessary_affinoid hA f hf hi p, fun H ↦
    realizes hA f hf hi p hπ ((perfectoid_iff hA f hf hi p hπ q hq).mpr H)⟩

end ScottishTwentyFive.Affinoid
end
