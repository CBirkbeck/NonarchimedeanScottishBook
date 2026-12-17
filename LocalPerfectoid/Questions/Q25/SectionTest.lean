module

public import LocalPerfectoid.Questions.Q25.DenseSections

/-! # A single congruence on the finite-level sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    {p : ℕ} [hp : Fact p.Prime] {D : Set B}

local notation "S" => powerBoundedSubring B

/-- The modulus and all approximating elements belong to D.
The set D need not be a ring or a subset of the power-bounded elements. -/
def SectionTest (D : Set B) (p : ℕ) : Prop :=
  IsBounded {x ∈ D | IsPowerBounded x} ∧
  ∃ v ∈ D, IsPseudoUniformizer v ∧ IsPowerBounded v ∧
    (∃ c : B, IsPowerBounded c ∧ (p : B) = v ^ p * c) ∧
    ∀ x ∈ D, IsPowerBounded x →
      ∃ y ∈ D, IsPowerBounded y ∧ ∃ c : B, IsPowerBounded c ∧ x - y ^ p = v ^ p * c

theorem section_iff (hD : Dense D) :
    IsPerfectoidTateRing p B ↔ SectionTest D p := by
  constructor
  · intro h
    have hu : IsUniform B := IsPerfectoidTateRing.isUniform p
    obtain ⟨u, hu', hd, _, _⟩ := h.exists_pseudoUniformizer
    obtain ⟨v, hv, hv', he⟩ := section_parameter hD u hu'
    have ht := (pow_dvd_pow_of_dvd he p).trans hd
    refine ⟨(uniform_dense hD).mp hu, v, hv, hv', mem_powerBoundedSubring.mp v.property, ?_, ?_⟩
    · simpa only [Subring.coe_natCast, Subring.coe_pow] using (lattice_dvd_iff _ _).mp ht
    intro x hx hpb
    let a : S := ⟨x, mem_powerBoundedSubring.mpr hpb⟩
    obtain ⟨z, hz⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
    obtain ⟨b, hb, hbz⟩ := close_section hD (v ^ p)
      (by rw [Subring.coe_pow]; exact hv'.isUnit.pow _) z
    have h₁ : v ^ p ∣ a - b ^ p := by
      simpa using dvd_add (ht.trans hz) (hbz.trans (sub_dvd_pow_sub_pow z b p))
    exact ⟨b, hb, mem_powerBoundedSubring.mp b.property, (lattice_dvd_iff _ _).mp h₁⟩
  rintro ⟨h, v, _, hv, hpb, hd, hroot⟩
  have : IsUniform B := (uniform_dense hD).mpr h
  let u : S := ⟨v, mem_powerBoundedSubring.mpr hpb⟩
  have hu : u ^ p ∣ (p : S) := by
    apply (lattice_dvd_iff _ _).mpr
    rw [Subring.coe_natCast, Subring.coe_pow]
    exact hd
  apply IsPerfectoidTateRing.of_surjective u hv hu
  intro x
  obtain ⟨a, ha, hxa⟩ := close_section hD (u ^ p) (by rw [Subring.coe_pow]; exact hv.isUnit.pow _) x
  obtain ⟨y, hy, hb, hey⟩ := hroot a ha (mem_powerBoundedSubring.mp a.property)
  let b : S := ⟨y, mem_powerBoundedSubring.mpr hb⟩
  have h₁ : u ^ p ∣ a - b ^ p := (lattice_dvd_iff _ _).mpr hey
  exact ⟨b, by simpa using dvd_add hxa h₁⟩

end ScottishTwentyFive.Eventual.Rigid
end
