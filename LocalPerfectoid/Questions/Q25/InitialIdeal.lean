module

public import LocalPerfectoid.Questions.Q25.Galois
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.ClosedIdeal

/-! # A radical initial ideal gives a distinguished presentation

The ideal in this criterion is the image of the kernel of the
presentation on integral series under coefficientwise reduction.
It belongs to the ordinary polynomial ring over the residue field.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber Topology Filter
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype I] [CommRing A] [Algebra K A]
local notation "T" => Disc.Tate I K
local notation "T°" => powerBoundedSubring T
variable (π : ↥(Disc.Tate I K) →ₐ[K] A)

/-- Reductions of all the relations in the integral Tate algebra. -/
def initialIdeal : Ideal (MvPolynomial I 𝓀[K]) :=
  Ideal.map (Disc.red (I := I) (K := K)) (RingHom.ker
    (π.toRingHom.comp (powerBoundedSubring T).subtype))

omit [CompleteSpace K] [Fintype I] in
/-- The reduction of a series is a relation just when its value has
a representative strictly inside the unit ball. -/
theorem mem_initialIdeal (x : T°) :
    Disc.red x ∈ initialIdeal π ↔ ∃ y : T, ‖y‖ < 1 ∧ π y = π (x : T) := by
  rw [initialIdeal, Ideal.mem_map_iff_of_surjective _ Disc.red_surj]
  constructor
  · rintro ⟨z, hz, he⟩
    have hz' : π (z : T) = 0 := RingHom.mem_ker.mp hz
    refine ⟨((x - z : T°) : T), (Disc.red_zero_iff _).mp (by rw [map_sub, he, sub_self]), ?_⟩
    change π ((x : T) - (z : T)) = _
    rw [map_sub, hz', sub_zero]
  · rintro ⟨y, hy, h⟩
    let z : T° := ⟨y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hy.le)⟩
    refine ⟨x - z, RingHom.mem_ker.mpr ?_, ?_⟩
    · change π ((x : T) - y) = 0
      rw [map_sub, h, sub_self]
    · rw [map_sub, (Disc.red_zero_iff z).mpr hy, sub_zero]

/-- Each coset has a minimum norm representative, whose norm equals
that of a scalar of the ground field. -/
theorem minimal_lift (hs : Surjective π) (x : A) :
    ∃ (y : T) (c : K), π y = x ∧ ‖c‖ = ‖y‖ ∧ ∀ z : T, π z = x → ‖y‖ ≤ ‖z‖ := by
  obtain ⟨a, rfl⟩ := hs x
  let J := RingHom.ker π.toRingHom
  let q := Ideal.Quotient.mk J a
  obtain ⟨y, hy, hn⟩ := J.exists_mk_eq_and_norm_eq_isRestricted_subring q
  obtain ⟨c, hc⟩ := J.exists_norm_eq_norm_quotient_isRestricted_subring q
  refine ⟨y, c, ?_, hc.trans hn.symm, ?_⟩
  · apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (Ideal.Quotient.eq.mp hy)
  · intro z hz
    have h : Ideal.Quotient.mk J z = q := Ideal.Quotient.eq.mpr
      (RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hz))
    rw [hn, ← h]
    exact Ideal.Quotient.norm_mk_le _ _

section Normed

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] (hB : IsAffinoidAlgebra K B) (q : ↥(Disc.Tate I K) →ₐ[K] B)
      (hs : Surjective q)

include hB hs in
theorem image_nilpotent (x : T°) (hx : IsTopologicallyNilpotent (q (x : T))) :
    Disc.red x ∈ (initialIdeal q).radical := by
  have := (isAffinoidAlgebra_tate (K := K) (σ := I)).isNoetherianRing
  have hopen := (hB.isOpenQuotientMap q hs).isOpenMap
  have hU : q '' {z : T | ‖z‖ < 1} ∈ 𝓝 (0 : B) :=
    (hopen _ (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨0, by simp, map_zero q⟩
  obtain ⟨n, z, hz, he⟩ := (show Tendsto (q (x : T) ^ · : ℕ → B) atTop (𝓝 0) from hx).eventually
    (eventually_mem_set.mpr hU) |>.exists
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact (mem_initialIdeal q _).mpr ⟨z, hz, by rw [Subring.coe_pow, map_pow, he]⟩

include hB hs in
/-- If the polynomial initial ideal is radical, the quotient map
lifts every power-bounded element to a series of norm at most one. -/
theorem distinguished (h : (initialIdeal q).IsRadical) (x : B)
    (hx : supSeminorm K x ≤ 1) : ∃ y : T, ‖y‖ ≤ 1 ∧ q y = x := by
  obtain ⟨y, c, hy, hc, hmin⟩ := minimal_lift q hs x
  refine ⟨y, ?_, hy⟩
  by_contra! hn
  have hc' : 1 < ‖c‖ := hn.trans_eq hc.symm
  have hc0 := norm_pos_iff.mp (zero_lt_one.trans hc')
  have hcy : ‖c⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, ← hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
  let z : T° := ⟨c⁻¹ • y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hcy)⟩
  have he : q (z : T) = c⁻¹ • x := (map_smul q c⁻¹ y).trans (congrArg _ hy)
  have hz : IsTopologicallyNilpotent (q (z : T)) := by
    rw [hB.isTopologicallyNilpotent_iff_supSeminorm_lt_one, he, supSeminorm_smul, norm_inv]
    exact (mul_le_of_le_one_right (by positivity) hx).trans_lt (inv_lt_one_of_one_lt₀ hc')
  obtain ⟨a, ha, ha'⟩ := (mem_initialIdeal q z).mp (h (image_nilpotent hB q hs z hz))
  have hle := hmin (c • a) (by rw [map_smul, ha', he, smul_inv_smul₀ hc0])
  rw [norm_smul, ← hc] at hle
  exact (mul_lt_of_lt_one_right (zero_lt_one.trans hc') ha).not_ge hle

end Normed

section Application

open TauCeti.Perfectoid TensorProduct

variable {R : Type} [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [CompleteSpace R]
    [Nontrivial R] (hR : IsAffinoidAlgebra K R) (f : R →ₐ[K] R) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    (n : ℕ) {L : Type} [NontriviallyNormedField L] [NormedAlgebra K L]
    [FiniteDimensional K L]

include hf in
/-- It suffices for the reduced image of any iterate to admit a
presentation with radical initial ideal after finite scalar extension. -/
theorem radical_test :
    letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
    ∀ (q : ↥(Disc.Tate I L) →ₐ[L] L ⊗[K] Q f n), Surjective q →
      (initialIdeal (K := L) (A := L ⊗[K] Q f n) (I := I) q).IsRadical →
        (AffinoidLimit f.toRingHom p ↔ Condition hR f p) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  intro q hs hr
  have hB : IsAffinoidAlgebra L (L ⊗[K] Q f n) := by
    apply (isAffinoidAlgebra_tate (K := L) (σ := I)).of_surjective q
    exact hs
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  exact bounded_test hR f hf p n q hs (distinguished hB q hs hr)

end Application
end ScottishTwentyFive.Eventual
end
