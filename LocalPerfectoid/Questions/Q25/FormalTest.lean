module

public import LocalPerfectoid.Questions.Q25.FormalHeight
public import LocalPerfectoid.Questions.Q25.FormalNil
public import LocalPerfectoid.Questions.Q25.FormalStep

/-! # Bounded criterion with a dynamically nilpotent initial ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] [Nontrivial A] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "T" => Disc.Tate I K
local notation "T°" => powerBoundedSubring T
local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "σ" => f.powerBoundedMap hA hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)

include hπ in
/-- The canonical reduction may be larger than the reduced special fibre of
this model. Finite height of the latter inside the former lets one descend a
deep p-power identity, then the dynamical hypothesis handles the nilradical. -/
theorem factor {k : ℕ} (hk : 0 < k) (hkill : Kills hA π f k) (H : Condition hA f p) :
    ∃ m : ℕ, ∀ i : I, ∃ y z : T°, ‖(z : T)‖ < 1 ∧
      (σ ^ m) ((φ) (Disc.coord (K := K) i)) = (φ y) ^ p + φ z := by
  obtain ⟨e, he⟩ := height hA π hπ p
  let t (i : I) := φ (Disc.coord (K := K) i)
  choose l a ha using fun i ↦ deep_iterate p τ ((condition_iff hA f p).mp H) (r (t i)) (e + 1)
  let n := Finset.univ.sup l
  have hn (i : I) : l i ≤ n * k :=
    (Finset.le_sup (f := l) (Finset.mem_univ i)).trans (Nat.le_mul_of_pos_right n hk)
  refine ⟨k + n * k, fun i ↦ ?_⟩
  obtain ⟨x, hx⟩ := preserves_iterate hA π hπ f hkill n (Disc.coord (K := K) i)
  let b := (τ ^ (n * k - l i)) (a i)
  have hb : r (φ x) = b ^ (p ^ (e + 1)) := by
    rw [← hx, reduction_pow]
    unfold b
    rw [← map_pow, ← ha]
    change (τ ^ (n * k)) (r (t i)) = ((τ ^ (n * k - l i)) * (τ ^ l i)) (r (t i))
    rw [← pow_add, Nat.sub_add_cancel (hn i)]
  obtain ⟨y, hy⟩ := he x b hb
  obtain ⟨z, hz, hz'⟩ := hkill (x - y ^ p)
    (by rw [map_sub, map_pow, map_sub, map_pow, hy, sub_self])
  obtain ⟨u, hu⟩ := preserves hA π hπ f hkill y
  rw [map_sub, map_pow, map_sub, map_pow, hu] at hz'
  refine ⟨u, z, hz, ?_⟩
  rw [pow_add]
  change (σ ^ k) ((σ ^ (n * k)) _) = _
  rw [hx, ← hz', add_sub_cancel]

include hπ hf in
/-- The bounded generic-field criterion holds provided some positive
iterate kills the nilpotent directions of a single presentation. -/
theorem bounded {k : ℕ} (hk : 0 < k) (hkill : Kills hA π f k) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  refine ⟨necessary hA f p hf, fun H ↦ ?_⟩
  obtain ⟨m, hm⟩ := factor hA π hπ f p hk hkill H
  exact Digits.of_formal_step hA π hπ f hf p m hm

end ScottishTwentyFive.Eventual.Formal
end
