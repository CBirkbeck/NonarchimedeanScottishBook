module
public import LocalPerfectoid.Questions.Q25.Varying
public import LocalPerfectoid.Questions.Q20.Reverse

/-! # Frobenius lifting at finite levels of a varying tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter UniformSpace

open scoped Pointwise
variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

/-- A test involving only equations in the given stage rings. -/
def FiniteRoots (v : A 0) (p : ℕ) : Prop :=
  ∀ i, ∀ a ∈ (S i).plus, ∃ j, ∃ hij : i ≤ j, ∃ b ∈ (S j).plus, ∃ c ∈ (S j).plus,
    σ i j hij a - b ^ p = (σ 0 j (Nat.zero_le _) v) ^ p * c

local notation "D" => lattice S σ hc hp hπ
local notation "l" => level S σ hc hp hπ

theorem together (i : ℕ) (x y : D) :
    ∃ j, i ≤ j ∧ ∃ b ∈ (S j).plus, ∃ c ∈ (S j).plus, l j b = x.val ∧ l j c = y.val := by
  obtain ⟨s, b, hb, he⟩ := (lattice_iff S σ hc hp hπ _).mp x.property
  obtain ⟨t, c, hc', he'⟩ := (lattice_iff S σ hc hp hπ _).mp y.property
  let j := max i (max s t)
  have hs : s ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht : t ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨j, le_max_left _ _, _, hp s j hs b hb, _, hp t j ht c hc',
    (compat S σ hc hp hπ _ _ _ _).trans he, (compat S σ hc hp hπ _ _ _ _).trans he'⟩

theorem finite_iff_lattice (p : ℕ) :
    FiniteRoots S σ π p ↔ ∀ x : D, ∃ y : D, (unit S σ hc hp hπ) ^ p ∣ x - y ^ p := by
  constructor
  · intro hf x
    obtain ⟨i, a, ha, he⟩ := (lattice_iff S σ hc hp hπ _).mp x.property
    obtain ⟨j, hij, b, hb, c, hc', he'⟩ := hf i a ha
    refine ⟨⟨_, level_mem S σ hc hp hπ j b hb⟩, ⟨_, level_mem S σ hc hp hπ j c hc'⟩, Subtype.ext ?_⟩
    have hh := congrArg (l j) he'
    rw [map_sub, map_pow, map_mul, map_pow, compat, compat, he] at hh
    exact hh
  intro h i a ha
  obtain ⟨y, c, he⟩ := h ⟨_, level_mem S σ hc hp hπ i a ha⟩
  obtain ⟨j, hij, b, hb, d, hd, hb', hd'⟩ := together S σ hc hp hπ i y c
  have he' : l j (σ i j hij a - b ^ p) = l j ((σ 0 j (Nat.zero_le _) π) ^ p * d) := by
    rw [map_sub, map_pow, map_mul, map_pow, compat, compat, hb', hd']
    exact congrArg (Subring.subtype D) he
  obtain ⟨k, hjk, hk⟩ := ker S σ hc hp hπ j _ _ he'
  refine ⟨k, hij.trans hjk, _, hp j k hjk b hb, _, hp j k hjk d hd, ?_⟩
  rw [map_sub, map_pow, map_mul, map_pow, DirectedSystem.map_map' σ,
    DirectedSystem.map_map' σ] at hk
  exact hk

/-- The equation can be tested before any topology is put on a limit.
The choice of plus ring is retained, also at points of higher rank. -/
theorem perfectoid_iff_finite (p : ℕ) [hpr : Fact p.Prime]
    (hd : ∃ a ∈ (S 0).plus, (p : A 0) = π ^ p * a) :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔ FiniteRoots S σ π p := by
  rw [finite_iff_lattice S σ hc hp hπ p]
  let v := unit S σ hc hp hπ
  have hv : IsPseudoUniformizer v.val := hπ.map (level_cont S σ hc hp hπ 0)
  have hi := isIntegral S σ hc hp hπ
  have hdiv : v ^ p ∣ (p : D) := by
    obtain ⟨a, ha, he⟩ := hd
    refine ⟨⟨_, level_mem S σ hc hp hπ 0 a ha⟩, Subtype.ext ?_⟩
    have h := congrArg (l 0) he
    rw [map_natCast, map_mul, map_pow] at h
    exact h
  constructor
  · intro _
    apply ScottishTwenty.Envelope.reflect_frobenius hi _ _ hdiv
    rw [Subring.coe_pow]
    exact hv.isUnit.pow _
  intro hs
  have hcl := hi.isIntegrallyClosedIn
  refine LocalPerfectoid.PerfectPoly.completion_perfectoid (w := v) (p := p) (D).subtype
    Subtype.val_injective ?_ ?_ hv hdiv hs ?_
  · rw [Subring.range_subtype]
    exact hi.isOpen
  · rw [Subring.range_subtype]
    exact isBounded_subring_of_hasBasis (basis S σ hc hp hπ)
  intro x hx
  exact (IsIntegrallyClosedIn.pow_dvd_pow_iff hpr.out.ne_zero hv.isUnit).mp hx

end ScottishTwentyFive.Eventual.Varying
end
