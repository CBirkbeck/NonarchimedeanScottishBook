module

public import LocalPerfectoid.Questions.Q39.Projected
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! # Transport of the intrinsic model under abstract ring isomorphisms

The isomorphism transports each finite list, the common rescaling unit,
and the test on every nonfield minimal prime quotient.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic

variable {B C : Type} [CommRing B] [CommRing C]

theorem UnitBound.map {x : B} (hx : UnitBound x) (e : B ≃+* C) :
    UnitBound (e x) := by
  intro c n
  obtain ⟨b, hb⟩ := hx (e.symm ∘ c) n
  refine ⟨Units.map e.toMonoidHom b, fun i hi m hm ↦ ?_⟩
  change IsUnit (1 - c i * (e b.val * e x ^ m))
  simpa only [Function.comp_apply, map_sub, map_one, map_mul, map_pow, e.apply_symm_apply]
    using (hb i hi m hm).map e

theorem unitBound_congr (e : B ≃+* C) (x : B) : UnitBound (e x) ↔ UnitBound x :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩

/-- Only the abstract ring structure is used to identify the model. -/
theorem Model.map {R : Subring B} (hR : Model R) (e : B ≃+* C) :
    Model (R.map e.toRingHom) := by
  have hm : minimalPrimes B = Ideal.comap e.toRingHom '' minimalPrimes C := by
    unfold minimalPrimes
    rw [← Ideal.comap_minimalPrimes_eq_of_surjective (f := e.toRingHom) e.surjective,
      ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have em : e x ∈ R.map e.toRingHom ↔ x ∈ R := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact e.injective he ▸ hz
    exact fun h ↦ ⟨x, h, rfl⟩
  rw [em, hR x, hm]
  simp only [Set.forall_mem_image,
    Ideal.isMaximal_comap_iff_of_bijective e.toRingHom e.bijective]
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  let E := Ideal.quotientEquiv (p.comap e.toRingHom) p e
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective p).symm
  exact (unitBound_congr E (Ideal.Quotient.mk _ x)).symm

end ScottishThirtyNine.Charts.Intrinsic
end
