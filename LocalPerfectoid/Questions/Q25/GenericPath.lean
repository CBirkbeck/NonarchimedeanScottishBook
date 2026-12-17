module

public import LocalPerfectoid.Questions.Q25.Paths
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! # Compatible generic specializations for a finite injective self-map -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open Function Topology Filter ScottishEighteen ScottishTwentyOne.Tilde
open ScottishTwentyFive.Affinoid

theorem minimal_of_comap {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.IsIntegral) (q : Ideal S) [q.IsPrime]
    (hq : q.comap φ ∈ minimalPrimes R) : q ∈ minimalPrimes S := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hφ⟩
  refine ⟨⟨inferInstance, bot_le⟩, fun r hr hrq ↦ ?_⟩
  have : r.IsPrime := hr.1
  by_contra h
  have hlt : r.comap φ < q.comap φ :=
    Ideal.IsIntegral.under_lt_under (R := R) (hrq.lt_of_not_ge h)
  exact hlt.not_ge (hq.2 ⟨inferInstance, bot_le⟩ hlt.le)

section Lift

variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (g : A →+* B) (hg : IsEmbedding g)

theorem injective_special_fibre :
    Injective (CanonicalReduction.map g hg.continuous (plus hg.continuous)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [CanonicalReduction.map_mk, Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal,
    RingHom.coe_restrict_apply] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal]
  change Tendsto (fun n : ℕ ↦ a.val ^ n) atTop (𝓝 0)
  rw [hg.isInducing.tendsto_nhds_iff, map_zero]
  simp only [Function.comp_def, map_pow]
  exact hx

/-- A topological embedding of Tate rings lifts every generic point of
the canonical reduction of the source to the adic spectrum of the target. -/
theorem lift_generic (q : minimalPrimes (CanonicalReduction A)) :
    ∃ x : spa (powerBoundedSubring B),
      (canonicalSpecialization (pull g hg.continuous x)).asIdeal = q.val := by
  obtain ⟨P, hP, hq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (injective_special_fibre g hg) _ q.property
  obtain ⟨x, hx⟩ := canonicalSpecialization_surjective (A := B) ⟨P, hP⟩
  refine ⟨x, ?_⟩
  rw [pull, canonicalSpecialization_spaComap, hx, PrimeSpectrum.comap_asIdeal]
  exact hq

end Lift

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsReduced A] [IsTateRing A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)

local notation "D" => CanonicalReduction A
local notation "σ" => AlgHom.toRingHom (f.reductionMap hA hA)

omit [IsReduced A] in
/-- A path in the adic spectra specializes to a path for the canonical
reduction endomorphism, also for points of arbitrary rank. -/
theorem specialization_step (x : Isometric.compatible f.toRingHom) (i : ℕ) :
    (canonicalSpecialization (x.val (i + 1))).asIdeal.comap σ =
      (canonicalSpecialization (x.val i)).asIdeal := by
  have := hA.isNoetherianRing
  have h : Continuous f.toRingHom := hA.continuous_algHom f
  have he : pull f.toRingHom h (x.val (i + 1)) = x.val i := by
    apply Subtype.ext
    rw [pull, spaComap_val]
    simpa only [step, Nat.add_sub_cancel_left, pow_one] using x.property i (i + 1) (Nat.le_succ _)
  have hr : CanonicalReduction.map f.toRingHom h (plus h) = σ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, CanonicalReduction.map_mk]
    change _ = f.reductionMap hA hA (Ideal.Quotient.mk (topologicallyNilpotentIdeal A) a)
    rw [AlgHom.reductionMap_mk]
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (f.coe_powerBoundedMap hA hA a).symm)
  rw [← he, pull, canonicalSpecialization_spaComap, PrimeSpectrum.comap_asIdeal, hr]

include hf hi in
/-- Every component of the canonical reduction is realized by a
compatible adic path specializing to generic points at every level. -/
theorem generic_path (q : minimalPrimes D) :
    ∃ x : Isometric.compatible f.toRingHom, ∃ v : ℕ → minimalPrimes D,
      v 0 = q ∧ (∀ n, (v (n + 1)).val.comap σ = (v n).val) ∧
      ∀ n, (canonicalSpecialization (x.val n)).asIdeal = (v n).val := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have := hA.isUniform
  let g := Analytic.inclusion (A := fun _ ↦ A) (step f.toRingHom) (embedding hA f hf hi) hπ 0
  have hg : IsEmbedding g := (Analytic.closed (A := fun _ ↦ A) (step f.toRingHom)
    (embedding hA f hf hi) hπ 0).isEmbedding
  obtain ⟨y, hy⟩ := lift_generic g hg q
  obtain ⟨E, hE⟩ := paths hA f hf hi hπ
  let x := E y
  have h₀ : x.val 0 = pull g hg.continuous y := by
    apply Subtype.ext
    rw [pull, spaComap_val]
    exact hE y 0
  rw [← h₀] at hy
  have hσ : RingHom.IsIntegral σ := f.isIntegral_reductionMap hA hA hf.to_isIntegral
  have hgen (n : ℕ) : (canonicalSpecialization (x.val n)).asIdeal ∈ minimalPrimes D := by
    induction n with
    | zero => rw [hy]; exact q.property
    | succ n ih =>
      exact minimal_of_comap σ hσ _ (by rw [specialization_step]; exact ih)
  exact ⟨x, fun n ↦ ⟨_, hgen n⟩, Subtype.ext hy, specialization_step hA f x, fun _ ↦ rfl⟩

end ScottishTwentyFive.Eventual.Local
end
