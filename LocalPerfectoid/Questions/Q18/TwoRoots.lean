module

public import LocalPerfectoid.Questions.Q18.AnyPrime

/-! # Producing trace witnesses by advancing twice in an arbitrary tower -/

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter

/-- The finite-level trace condition relative to chosen rings of integral
elements. Taking the maximal plus rings recovers `TraceCriterion`. -/
def PlusTraceCriterion (p : ℕ) {A : ℕ → Type}
    [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)]
    [∀ i, IsTateRing (A i)] (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j) : Prop :=
  ∃ n, ∃ v : A n, IsPseudoUniformizer v ∧
    (∃ e ∈ (S n).plus, (p : A n) = v ^ (2 * p + 2) * e) ∧
    ∀ i, ∀ hi : n ≤ i, ∀ a ∈ (S i).plus,
      ∃ j, ∃ hj : i ≤ j,
        HasTrace p (S j).plus (σ n j (hi.trans hj) v) (σ i j hj a)

theorem plusTraceCriterion_powerBounded (p : ℕ) (A : ℕ → Type)
    [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)]
    [∀ i, IsTateRing (A i)] (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j) :
    PlusTraceCriterion p (fun i ↦ Pair.powerBounded (A i)) σ ↔ TraceCriterion p A σ := by
  simp only [PlusTraceCriterion, TraceCriterion, Pair.powerBounded_plus]

/-- A plus ring is complete in its subspace topology, so geometric series
in it do not require uniformity of the Tate ring. -/
theorem plus_jacobson {B : Type} [CommRing B] [UniformSpace B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniformAddGroup B] [CompleteSpace B]
    [T2Space B] (S : Pair B) {v : B} (hv : IsTopologicallyNilpotent v) :
    ∀ r ∈ S.plus, ∃ y ∈ S.plus, (v * r + 1) * y = 1 := by
  intro r hr
  let R := S.plus
  have hc : IsClosed (R : Set B) :=
    R.toAddSubgroup.isClosed_of_isOpen S.isRingOfIntegralElements.isOpen
  have : CompleteSpace R := hc.completeSpace_coe
  have ht : IsTopologicallyNilpotent (v * r) := by
    rw [mul_comm]
    exact (S.isRingOfIntegralElements.isPowerBounded_of_mem hr).isTopologicallyNilpotent_mul hv
  let x : R := ⟨v * r, S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent ht⟩
  have hx : IsTopologicallyNilpotent x := tendsto_subtype_rng.mpr ht
  have hu : IsUnit (x + 1) := add_comm (1 : R) x ▸ hx.isUnit_one_add
  exact ⟨(↑hu.unit⁻¹ : R), (↑hu.unit⁻¹ : R).property, congrArg Subtype.val hu.mul_val_inv⟩

/-- Two successive finite-stage root approximations suffice for every
trace test. The continuous transition maps need not be injective. -/
theorem trace_of_level_roots (p : ℕ) [Fact p.Prime] (A : ℕ → Type)
    [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)] [∀ i, IsTopologicalRing (A i)]
    [∀ i, IsTateRing (A i)] [∀ i, IsUniformAddGroup (A i)]
    [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]
    (S : ∀ i, Pair (A i)) (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    (n : ℕ) (v : A n) (hv : IsPseudoUniformizer v)
    (he : ∃ e ∈ (S n).plus, (p : A n) = v ^ (2 * p + 2) * e)
    (hr : ∀ i, ∀ hi : n ≤ i, ∀ a ∈ (S i).plus,
      ∃ j, ∃ hj : i ≤ j, ∃ b ∈ (S j).plus, ∃ c ∈ (S j).plus,
        σ i j hj a - b ^ p = (σ n j (hi.trans hj) v) ^ (2 * p + 2) * c) :
    PlusTraceCriterion p S σ := by
  refine ⟨n, v, hv, he, ?_⟩
  obtain ⟨e, he, heq⟩ := he
  intro i hi a ha
  obtain ⟨j, hj, b, hb, d₁, hd₁, h₁⟩ := hr i hi a ha
  obtain ⟨k, hk, c, hc', d₂, hd₂, h₂⟩ := hr j (hi.trans hj) b hb
  let hnk := hi.trans (hj.trans hk)
  have hπ := hv.map (hc n k hnk)
  have he' := congrArg (σ n k hnk) heq
  rw [map_natCast, map_mul, map_pow] at he'
  have h₁' := congrArg (σ j k hk) h₁
  rw [map_sub, map_pow, map_mul, map_pow, DirectedSystem.map_map' σ,
    DirectedSystem.map_map' σ] at h₁'
  exact ⟨k, hj.trans hk, trace_of_two_roots p (S k).plus
    ((S k).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent)
    hπ.isUnit (hp n k hnk e he) he' (plus_jacobson (S k) hπ.isTopologicallyNilpotent)
    (hp i k (hj.trans hk) a ha) (hp j k hk b hb) hc' (hp j k hk d₁ hd₁) hd₂ h₁' h₂⟩

end ScottishEighteen
end
