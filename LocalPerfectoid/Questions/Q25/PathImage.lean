module

public import LocalPerfectoid.Questions.Q25.PathPowers
public import LocalPerfectoid.Questions.Q25.DeepRoots

/-! # Pointwise fraction tests on reduced iterate images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (p : ℕ)

local notation "σ" => f.toRingHom

/-- The reduction test gives a single numerator and denominator one,
simultaneously at every path. -/
theorem path_powers [Nontrivial A] [Fact p.Prime] [IsPerfectoidField p K]
    (H : Condition hA f p) : PathPowers σ p := by
  intro x a m
  let r := Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
  obtain ⟨n, b, hb⟩ := deep_iterate p _ ((condition_iff hA f p).mp H) (r a) m
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← reduction_pow] at hb
  let z := (f.powerBoundedMap hA hA ^ n) a - y ^ (p ^ m)
  have hz : z ∈ topologicallyNilpotentIdeal A :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by unfold z; rw [map_sub, map_pow, hb, sub_self])
  have ht := Valuation.IsContinuous.lt_one_of_isTopologicallyNilpotent
    ((isContinuous_def _).mp ((mem_spa_iff _ _).mp (x.val n).property).1)
    (mem_topologicallyNilpotentIdeal.mp hz)
  refine ⟨n, y.val, 1, ?_⟩
  rw [one_pow, mul_one, map_one]
  rw [← pb_pow hA f n a]
  exact ht

variable (n : ℕ)
local notation "J" => equations f n
local notation "α" => Ideal.Quotient.mk (equations f n)
local notation "g" => AlgHom.toRingHom (next f n)

include hA in
/-- A bounded element on the quotient lifts to a bounded element after
a fixed shift. Shift the path by exactly the same amount. -/
theorem path_image (H : PathPowers σ p) :
    letI := hA.isClosed_ideal J
    PathPowers g p := by
  let := hA.isClosed_ideal J
  let := IsTateRing.of_normedAlgebra K A
  obtain ⟨e, he⟩ := paths hA f n
  intro x a m
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.val
  have hy := bounded_iterate hA f n b (hb.symm ▸ a.property)
  let y : Isometric.compatible σ := ⟨fun i ↦ (e x).val (i + n), by
    intro i j hij
    have h := (e x).property (i + n) (j + n) (Nat.add_le_add_right hij n)
    rwa [step, Nat.add_sub_add_right] at h⟩
  obtain ⟨k, u, v, hu⟩ := H y ⟨_, hy⟩ m
  change ((e x).val (k + n)).val.valuation ((σ ^ k) ((σ ^ n) b) * v ^ (p ^ m) - u ^ (p ^ m)) <
    ((e x).val (k + n)).val.valuation (v ^ (p ^ m)) at hu
  rw [he, lt_iff_not_ge] at hu
  refine ⟨k + n, α u, α v, ?_⟩
  have hc : (g ^ (k + n)) a.val = α ((σ ^ k) ((σ ^ n) b)) := by
    rw [← hb]
    have Hc := DFunLike.congr_fun (comm f n (k + n)) b
    rw [RingHom.comp_apply, RingHom.comp_apply, pow_add σ] at Hc
    exact Hc
  rw [hc, lt_iff_not_ge]
  intro h
  apply hu
  rw [valuation_le_iff, comap_vle, map_sub, map_mul, map_pow, map_pow, ← valuation_le_iff]
  exact h

end ScottishTwentyFive.Eventual.Local
end
