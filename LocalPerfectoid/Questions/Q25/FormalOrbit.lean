module

public import LocalPerfectoid.Questions.Q25.FormalPolynomial
public import LocalPerfectoid.Questions.Q25.FormalChain

/-! # A finite stopping rule for the substitution condition -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    {n : ℕ} (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A)

local notation "T" => Disc.Tate (Fin n) K
local notation "T°" => powerBoundedSubring T
local notation "P" => MvPolynomial (Fin n) 𝓀[K]
local notation "ρ" => Disc.red (I := Fin n) (K := K)
local notation "Φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "σ" => f.powerBoundedMap hA hA

/-- Polynomial substitution on the initial presentation. -/
def substitution (t : Fin n → T°) : P →+* P :=
  (MvPolynomial.aeval (fun i ↦ ρ (t i))).toRingHom

/-- Iterate an integral coordinate lift without invoking any reducedness. -/
theorem iter (t : Fin n → T°)
    (ht : ∀ i, σ (Φ (Disc.coord (K := K) i)) = Φ (t i)) (m : ℕ) (x : T°) :
    ∃ y : T°, (σ ^ m) (Φ x) = Φ y ∧
      ρ y = (substitution t ^ m) (ρ x) := by
  induction m with
  | zero => exact ⟨x, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := subst hA π f 1 t (by rw [pow_one]; exact ht) a
    rw [pow_one] at hb
    refine ⟨b, ?_, ?_⟩
    · rw [pow_succ']
      change σ ((σ ^ m) (Φ x)) = _
      rw [ha, hb]
    · rw [pow_succ']
      change ρ b = substitution t ((substitution t ^ m) (ρ x))
      rw [← ha']
      exact hb'

/-- An integral coordinate lift preserves the polynomial ideal, so that
successive inverse images form an ascending chain. -/
theorem stable_ideal (t : Fin n → T°)
    (ht : ∀ i, σ (Φ (Disc.coord (K := K) i)) = Φ (t i)) :
    ∀ a ∈ initialIdeal π, substitution t a ∈ initialIdeal π := by
  intro a ha
  unfold initialIdeal at ha
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective ρ Disc.red_surj).mp ha
  obtain ⟨y, hy, he⟩ := iter hA π f t ht 1 x
  rw [pow_one] at he
  rw [← he]
  have hx' : Φ x = 0 := Subtype.ext (by
    rw [AlgHom.coe_powerBoundedMap, Subring.coe_zero]
    exact RingHom.mem_ker.mp hx)
  rw [hx', map_zero] at hy
  apply (mem_initialIdeal π _).mpr
  exact ⟨0, by simp, by rw [map_zero, ← π.coe_powerBoundedMap isAffinoidAlgebra_tate hA, ← hy,
    Subring.coe_zero]⟩

include hπ in
theorem dynamic {m : ℕ} (t : Fin n → T°)
    (ht : ∀ i, σ (Φ (Disc.coord (K := K) i)) = Φ (t i)) :
    Kills hA π f m ↔ (initialIdeal π).radical ≤ pull (substitution t) (initialIdeal π) m := by
  choose a ha he using fun i ↦ iter hA π f t ht m (Disc.coord (K := K) i)
  have hm : (MvPolynomial.aeval (fun i ↦ ρ (a i))).toRingHom = substitution t ^ m := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.aeval (fun j ↦ ρ (a j)) (MvPolynomial.C c) = _
      rw [MvPolynomial.aeval_C]
      symm
      rw [RingHom.coe_pow]
      exact iterate_fixed (show substitution t (MvPolynomial.C c) = MvPolynomial.C c from
        MvPolynomial.aeval_C _ _) _
    · intro i
      change MvPolynomial.aeval (fun j ↦ ρ (a j)) (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X, he, Disc.red_coord]
  rw [polynomial_iff hA π hπ f m a ha]
  unfold pull
  rw [← hm]
  rfl

variable [Nontrivial A] (hf : f.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

include hπ hf in
/-- The chain always stops. At its first equality one can decide whether
any positive iterate kills the nilpotent directions. If so the bounded
generic-field criterion on the original canonical reduction is exact. -/
theorem stopping (t : Fin n → T°)
    (ht : ∀ i, σ (Φ (Disc.coord (K := K) i)) = Φ (t i)) :
    let J := initialIdeal π
    let L := pull (substitution t) J
    (∃ m, L m = L (m + 1)) ∧
    ∀ m, L m = L (m + 1) →
      (J.radical ≤ L m ↔ ∃ k : ℕ, 0 < k ∧ Kills hA π f k) ∧
      (J.radical ≤ L m → (AffinoidLimit f.toRingHom p ↔ Condition hA f p)) := by
  have hu := stable_ideal hA π f t ht
  refine ⟨pull_stops _ _ hu, fun m hm ↦ ?_⟩
  have he : (initialIdeal π).radical ≤ pull (substitution t) (initialIdeal π) m ↔
      ∃ k : ℕ, 0 < k ∧ Kills hA π f k := by
    rw [pull_iff _ _ hu m hm]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ (dynamic hA π hπ f (m := k) t ht).symm
  refine ⟨he, fun h ↦ ?_⟩
  obtain ⟨k, hk, hkill⟩ := he.mp h
  exact bounded hA π hπ f hf p hk hkill

end ScottishTwentyFive.Eventual.Formal
end
