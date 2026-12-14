module

public import LocalPerfectoid.Shared.FibreStableAlgebra
public import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Transfer of uniformity from a bound on the inverse image of an open subring
-/

public section
namespace LocalPerfectoid.Fibres

open TauCeti.Huber Topology Pointwise

theorem uniform_transfer {S R : Type*} [CommRing S] [CommRing R]
    [TopologicalSpace S] [TopologicalSpace R] [IsTopologicalRing S] [IsTopologicalRing R]
    [IsTateRing S] [IsHuberRing R] [IsUniform R] (j : S →+* R) (hj : Continuous j)
    (W : Subring S) (V : Subring R) (hb : IsBounded (W : Set S)) (ho : IsOpen (V : Set R))
    (w : S) (hw : IsPseudoUniformizer w)
    (h : ∃ n : ℕ, ∀ x : S, j x ∈ V → w^n*x ∈ W) : IsUniform S := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := (IsUniform.isBounded_setOf_isPowerBounded (A := R)).exists_pow_mul_subset
    (hw.map hj).isTopologicallyNilpotent (ho.mem_nhds V.zero_mem)
  have hu := hw.isUnit.pow (n+m)
  apply isUniform_iff.mpr
  refine ((isBounded_singleton (↑hu.unit⁻¹ : S)).mul hb).subset ?_
  intro x hx
  have hmx : j (w^m*x) ∈ V := by
    rw [map_mul, map_pow]
    exact hm (Set.mul_mem_mul (Set.mem_singleton _)
      ((show IsPowerBounded x from hx).map_of_isTateRing hj.continuousAt))
  have hxw : w^(n+m) * x ∈ W := by rw [pow_add, mul_assoc]; exact hn _ hmx
  refine ⟨_, Set.mem_singleton _, _, hxw, ?_⟩
  change (↑hu.unit⁻¹ : S) * (w ^ (n + m) * x) = x
  rw [← mul_assoc, hu.val_inv_mul, one_mul]

end LocalPerfectoid.Fibres
