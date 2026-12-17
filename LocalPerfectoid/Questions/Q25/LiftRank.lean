module

public import LocalPerfectoid.Questions.Q25.RankOne
public import LocalPerfectoid.Questions.Q25.GenericPath

/-! # Rank-one lifts of generic points of canonical reduction -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open Function Topology ScottishTwentyOne.Tilde

variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (g : A →+* B) (hg : IsEmbedding g)

/-- Lift a generic point of the canonical reduction along an embedding of
Tate rings to a rank-one adic point. Vertical generization only shrinks the
center, hence the contracted center stays equal to the given minimal prime. -/
theorem lift_generic_rank_one (q : minimalPrimes (CanonicalReduction A)) :
    ∃ y : spa (powerBoundedSubring B),
      @ValuativeRel.IsRankLeOne B _ y.val.toValuativeRel ∧
      (canonicalSpecialization (pull g hg.continuous y)).asIdeal = q.val := by
  obtain ⟨v, hv⟩ := lift_generic g hg q
  obtain ⟨y, hr, _, hy⟩ := rank_one_above v
  have h : (canonicalSpecialization y).asIdeal ≤ (canonicalSpecialization v).asIdeal := by
    intro b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [mk_mem_canonicalSpecialization_asIdeal_iff] at hb ⊢
    simpa only [map_one] using hy a 1 (by rw [map_one]; exact hb)
  have hq : (canonicalSpecialization (pull g hg.continuous y)).asIdeal ≤ q.val := by
    rw [← hv, pull, canonicalSpecialization_spaComap, canonicalSpecialization_spaComap,
      PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_mono h
  exact ⟨y, hr, hq.antisymm (q.property.2 ⟨inferInstance, bot_le⟩ hq)⟩

end ScottishTwentyFive.Eventual.Local
end
