module

public import LocalPerfectoid.Questions.Q39.Components
public import LocalPerfectoid.Questions.Q39.Projected
public import LocalPerfectoid.Questions.Q32.Strict
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.ClosedIdeal

/-! # Component tests and arbitrary-radius quotient presentations -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B]

/-- Recover the model once the unit test has been proved on nonfield
minimal components. Isolated field components impose no restriction. -/
theorem projected_model_of_unitBound [IsTateRing B] [IsNoetherianRing B]
    (e : powerBoundedSubring B) (he : IsIdempotentElem e)
    (hp : ∀ p ∈ minimalPrimes B, (p.IsMaximal → 1 - (e : B) ∈ p) ∧
                             (¬p.IsMaximal → (e : B) ∈ p))
    (hU : ∀ p ∈ minimalPrimes B, ¬p.IsMaximal →
      ∀ x : B ⧸ p, UnitBound x ↔ IsPowerBounded x) :
    Model (projected e he) := by
  intro x
  change (1 - e.val) * x ∈ powerBoundedSubring B ↔ _
  rw [mem_powerBoundedSubring, powerBounded_iff_minimal]
  have eq (p : Ideal B) (h : p ∈ minimalPrimes B) (hn : ¬p.IsMaximal) :
      UnitBound (Ideal.Quotient.mk p x) ↔
        IsPowerBounded (Ideal.Quotient.mk p ((1 - e.val) * x)) := by
    rw [map_mul, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr ((hp p h).2 hn),
      sub_zero, one_mul]
    exact hU p h hn _
  constructor
  · exact fun h p hp' hn ↦ (eq p hp' hn).mpr (h p hp')
  intro h p hp'
  by_cases hm : p.IsMaximal
  · rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ((hp p hp').1 hm), zero_mul]
    exact isPowerBounded_zero
  exact (eq p hp' hm).mp (h p hp' hm)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra K B] [CompleteSpace B] {n : ℕ} (r : Fin n → ℝ) [∀ i, Fact (0 < r i)]
  (q : Disc K r →ₐ[K] B) (hc : Continuous q) (hs : Function.Surjective q)

omit [IsUltrametricDist B] in
include hc hs in
/-- Every ideal of an arbitrary-radius Banach quotient is closed. -/
theorem radius_closed (p : Ideal B) : IsClosed (p : Set B) := by
  let u : Disc K r →L[K] B := ⟨q.toLinearMap, hc⟩
  have ho : IsOpenMap q := u.isOpenMap hs
  apply (ho.isQuotientMap hc hs).isCoinducing.isClosed_preimage.mp
  exact TauCeti.MvPowerSeries.isClosed_ideal_isRestrictedSubring (p.comap q.toRingHom)

omit [IsUltrametricDist B] [CompleteSpace K] [CompleteSpace B] in
include hc hs in
/-- The presentation of the quotient has exactly the original radii. -/
theorem quotient_radius (p : Ideal B) :
    Continuous ((Ideal.Quotient.mkₐ K p).comp q) ∧
      Function.Surjective ((Ideal.Quotient.mkₐ K p).comp q) :=
  ⟨(show Continuous (Ideal.Quotient.mk p) from continuous_quot_mk).comp hc,
    (Ideal.Quotient.mkₐ_surjective K p).comp hs⟩

include hc hs in
/-- It suffices to verify the unit criterion on nonfield domain quotients
of this same polydisc. -/
theorem unitBound_components
    (hU : ∀ {C : Type} [NormedCommRing C] [IsUltrametricDist C]
      [NormedAlgebra K C] [CompleteSpace C] [IsDomain C] (f : Disc K r →ₐ[K] C),
      Continuous f → Function.Surjective f → ¬IsField C →
        ∀ x : C, UnitBound x ↔ IsPowerBounded x)
    (p : Ideal B) (hp : p ∈ minimalPrimes B) (hm : ¬p.IsMaximal) :
    ∀ x : B ⧸ p, UnitBound x ↔ IsPowerBounded x := by
  have : IsClosed (p : Set B) := radius_closed r q hc hs p
  have : p.IsPrime := hp.1.1
  obtain ⟨hc', hs'⟩ := quotient_radius r q hc hs p
  exact hU _ hc' hs' (fun hf ↦ hm (Ideal.Quotient.maximal_of_isField p hf))

end ScottishThirtyNine.Charts.Intrinsic
end
