module

public import LocalPerfectoid.Questions.Q11.Pullback
import Mathlib.RingTheory.Finiteness.Nakayama

/-! # Surjective affinoid subdomain maps are clopen -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {f : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}

theorem ker_iff (hA : IsAffinoidAlgebra K A) (h : IsAffinoidSubdomainMap f U)
    (hf : Function.Surjective f) (x : MaximalSpectrum A) :
    x ∈ U ↔ RingHom.ker f.toRingHom ≤ x.asIdeal := by
  constructor
  · rw [← h.range_maximalSpectrumComap hA]
    rintro ⟨y, rfl⟩ a ha
    rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap]
    change f a ∈ y.asIdeal
    rw [show f a = 0 from ha]
    exact y.asIdeal.zero_mem
  intro hx
  have hn : x.asIdeal.map f.toRingHom ≠ ⊤ := by
    intro he
    have he' := Ideal.comap_map_of_surjective f.toRingHom hf x.asIdeal
    rw [he, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hx] at he'
    exact x.isMaximal.ne_top he'.symm
  obtain ⟨J, hJ, hxJ⟩ := Ideal.exists_le_maximal _ hn
  let y : MaximalSpectrum B := ⟨J, hJ⟩
  have he : x = h.isAffinoidAlgebra.maximalSpectrumComap f y := by
    apply MaximalSpectrum.ext
    apply x.isMaximal.eq_of_le (MaximalSpectrum.isMaximal _).ne_top
    rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal]
    exact Ideal.map_le_iff_le_comap.mp hxJ
  rw [he]
  exact h.range_maximalSpectrumComap_subset ⟨y, rfl⟩

/-- A surjective affinoid subdomain map cuts out a clopen component.
The quotient by the square of the kernel tests idempotence of the
kernel without any reducedness hypothesis. -/
theorem clopen (hA : IsAffinoidAlgebra K A) (h : IsAffinoidSubdomainMap f U)
    (hf : Function.Surjective f) :
    ∃ e : A, IsIdempotentElem e ∧ U = (MaximalSpectrum.basicOpen e : Set (MaximalSpectrum A)) := by
  let I := RingHom.ker f.toRingHom
  have hsq (x : MaximalSpectrum A) (hx : I * I ≤ x.asIdeal) : x ∈ U := by
    rw [ker_iff hA h hf]
    intro a ha
    exact (x.isMaximal.isPrime.mem_or_mem (hx (Ideal.mul_mem_mul ha ha))).elim id id
  have hi : I ≤ I • I := by
    intro a ha
    change a ∈ I * I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (h.quotientAlgEquiv hA hsq).injective
    rw [h.quotientAlgEquiv_mk, show f a = 0 from ha, map_zero, map_zero]
  have := hA.isNoetherianRing
  obtain ⟨e, he, hann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I I (IsNoetherian.noetherian I) hi
  have he' : IsIdempotentElem e := by
    have h := hann _ he
    rwa [smul_eq_mul, mul_sub, mul_one, sub_eq_zero] at h
  refine ⟨e, he', ?_⟩
  ext x
  rw [ker_iff hA h hf, SetLike.mem_coe, MaximalSpectrum.mem_basicOpen]
  refine ⟨fun hx hxe ↦ x.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr ?_), ?_⟩
  · simpa using x.asIdeal.sub_mem hxe (hx he)
  intro hn a ha
  exact (x.isMaximal.isPrime.mem_or_mem (show e * a ∈ x.asIdeal from by
    rw [show e * a = 0 from hann a ha]; exact x.asIdeal.zero_mem)).resolve_left hn

end ScottishEleven.Refine
end
