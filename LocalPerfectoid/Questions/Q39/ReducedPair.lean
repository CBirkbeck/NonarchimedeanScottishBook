module

public import LocalPerfectoid.Questions.Q39.RadiusIntrinsic

/-! # The power-bounded subring under a quotient by a nil ideal

For a noetherian Tate ring every lift of a power-bounded element through
such a quotient is power-bounded, by testing the minimal components.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Reduction
open TauCeti TauCeti.Huber Topology

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (I : Ideal B) (hI : I ≤ nilradical B)

include hI in
theorem nil_kernel (a : B) (ha : Ideal.Quotient.mk I a = 0) :
    IsNilpotent a ∧ a ∈ powerBoundedSubring B := by
  have hn := mem_nilradical.mp (hI (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  exact ⟨hn, mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent hn.isTopologicallyNilpotent)⟩

variable [IsNoetherianRing B]

include hI in
theorem powerBounded_quotient_iff (a : B) :
    Ideal.Quotient.mk I a ∈ powerBoundedSubring (B ⧸ I) ↔ a ∈ powerBoundedSubring B := by
  rw [mem_powerBoundedSubring, mem_powerBoundedSubring]
  refine ⟨fun h ↦ (Intrinsic.powerBounded_iff_minimal a).mpr ?_, fun h ↦ h.quotientMk I⟩
  intro J hJ
  have : J.IsPrime := hJ.1.1
  have hIJ := hI.trans (nilradical_le_prime J)
  have hq : IsQuotientMap (Ideal.Quotient.mk I) := QuotientAddGroup.isQuotientMap_mk _
  have hc : Continuous (Ideal.Quotient.factor hIJ) :=
    hq.continuous_iff.mpr (show Continuous (Ideal.Quotient.mk J) from continuous_quot_mk)
  rw [← Ideal.Quotient.factor_mk hIJ]
  exact h.map_of_isTateRing hc.continuousAt

include hI in
theorem pair_surjective :
    ∃ φ : powerBoundedSubring B →+* powerBoundedSubring (B ⧸ I),
      Function.Surjective φ ∧ ∀ a, (φ a : B ⧸ I) = Ideal.Quotient.mk I a := by
  let φ := (Ideal.Quotient.mk I).restrict (powerBoundedSubring B)
    (powerBoundedSubring (B ⧸ I)) fun a ↦ (powerBounded_quotient_iff I hI a).mpr
  refine ⟨φ, ?_, fun _ ↦ rfl⟩
  intro a
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a.val
  exact ⟨⟨x, (powerBounded_quotient_iff I hI x).mp (hx.symm ▸ a.property)⟩, Subtype.ext hx⟩

end ScottishThirtyNine.Charts.Reduction
end
