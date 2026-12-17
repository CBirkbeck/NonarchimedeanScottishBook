module
public import LocalPerfectoid.Questions.Q25.FiniteRoots

/-! # A finite-stage power test with a late parameter for arbitrary Tate towers -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter UniformSpace

open scoped Pointwise
variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

local notation "D" => lattice S σ hc hp hπ
local notation "l" => level S σ hc hp hπ

variable (p : ℕ) (n : ℕ) (v : A n) (hv : IsPseudoUniformizer v)

def parameterAt (hv : IsPseudoUniformizer v) : D :=
  ⟨l n v, level_mem S σ hc hp hπ n _
    ((S n).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hv.isTopologicallyNilpotent)⟩

/-- The prime and the precision need not coincide. The equation is
imposed only after the stage where the parameter was found. -/
def RootsAt (k : ℕ) : Prop :=
  ∀ i, ∀ hi : n ≤ i, ∀ a ∈ (S i).plus,
    ∃ j, ∃ hj : i ≤ j, ∃ b ∈ (S j).plus, ∃ c ∈ (S j).plus,
      σ i j hj a - b ^ p = (σ n j (hi.trans hj) v) ^ k * c

theorem rootsAt_iff (k : ℕ) :
    RootsAt S σ p n v k ↔
      ∀ x : D, ∃ y : D, (parameterAt S σ hc hp hπ n v hv) ^ k ∣ x - y ^ p := by
  constructor
  · intro hf x
    obtain ⟨i, h, a, ha, _, _, hx, _⟩ := together S σ hc hp hπ n x x
    obtain ⟨j, hj, b, hb, c, hc', he⟩ := hf i h a ha
    refine ⟨⟨_, level_mem S σ hc hp hπ j b hb⟩, ⟨_, level_mem S σ hc hp hπ j c hc'⟩, Subtype.ext ?_⟩
    have hh := congrArg (l j) he
    rw [map_sub, map_pow, map_mul, map_pow, compat, compat, hx] at hh
    exact hh
  intro h i hi a ha
  obtain ⟨y, c, he⟩ := h ⟨_, level_mem S σ hc hp hπ i a ha⟩
  obtain ⟨j, hij, b, hb, d, hd, hb', hd'⟩ := together S σ hc hp hπ i y c
  have he' : l j (σ i j hij a - b ^ p) = l j ((σ n j (hi.trans hij) v) ^ k * d) := by
    rw [map_sub, map_pow, map_mul, map_pow, compat, compat, hb', hd']
    exact congrArg (Subring.subtype D) he
  obtain ⟨k, hjk, hk⟩ := ker S σ hc hp hπ j _ _ he'
  refine ⟨k, hij.trans hjk, _, hp j k hjk b hb, _, hp j k hjk d hd, ?_⟩
  rw [map_sub, map_pow, map_mul, map_pow, DirectedSystem.map_map' σ,
    DirectedSystem.map_map' σ] at hk
  exact hk

theorem parameterAt_dvd {k : ℕ} (hd : ∃ a ∈ (S n).plus, (p : A n) = v ^ k * a) :
    (parameterAt S σ hc hp hπ n v hv) ^ k ∣ (p : D) := by
  obtain ⟨a, ha, he⟩ := hd
  refine ⟨⟨_, level_mem S σ hc hp hπ n a ha⟩, Subtype.ext ?_⟩
  have h := congrArg (l n) he
  rw [map_natCast, map_mul, map_pow] at h
  exact h

variable [hpr : Fact p.Prime]

include hv in
theorem rootsAt_of_perfectoid [IsPerfectoidTateRing p (Limit S σ hc hp hπ)] {k : ℕ}
    (hd : ∃ a ∈ (S n).plus, (p : A n) = v ^ k * a) :
    RootsAt S σ p n v k := by
  apply (rootsAt_iff S σ hc hp hπ p n v hv k).mpr
  have hu : IsPseudoUniformizer (l n v) := hv.map (level_cont S σ hc hp hπ n)
  apply ScottishTwenty.Envelope.reflect_frobenius (isIntegral S σ hc hp hπ) _ _
    (parameterAt_dvd S σ hc hp hπ p n v hv hd)
  rw [Subring.coe_pow]
  exact hu.isUnit.pow _

include hv in
theorem perfectoid_iff_rootsAt (hd : ∃ a ∈ (S n).plus, (p : A n) = v ^ p * a) :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔ RootsAt S σ p n v p := by
  refine ⟨fun _ ↦ rootsAt_of_perfectoid S σ hc hp hπ p n v hv hd, fun ht ↦ ?_⟩
  let w := parameterAt S σ hc hp hπ n v hv
  have hu : IsPseudoUniformizer w.val := hv.map (level_cont S σ hc hp hπ n)
  have hI := isIntegral S σ hc hp hπ
  have hcl := hI.isIntegrallyClosedIn
  have hdiv := parameterAt_dvd S σ hc hp hπ p n v hv hd
  have hr := (rootsAt_iff S σ hc hp hπ p n v hv p).mp ht
  refine LocalPerfectoid.PerfectPoly.completion_perfectoid (w := w) (p := p) (D).subtype
    Subtype.val_injective ?_ ?_ hu hdiv hr ?_
  · rw [Subring.range_subtype]
    exact hI.isOpen
  · rw [Subring.range_subtype]
    exact isBounded_subring_of_hasBasis (basis S σ hc hp hπ)
  intro x hx
  exact (IsIntegrallyClosedIn.pow_dvd_pow_iff hpr.out.ne_zero hu.isUnit).mp hx

end ScottishTwentyFive.Eventual.Varying
end
