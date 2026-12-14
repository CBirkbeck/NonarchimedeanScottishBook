module

public import LocalPerfectoid.Shared.BlockShift
public import LocalPerfectoid.Shared.Cover
public import LocalPerfectoid.Shared.ExtendedPerfect
public import LocalPerfectoid.Shared.Lattice
public import LocalPerfectoid.Shared.Outer

/-!
# The four outer chart rings

Using the block shift, the homomorphism from the large comparison ring
preserves a uniform bound on its whole unit ball. We do not assume the
target of this map is uniform. Continuity allows the factorisation to pass
to the completions.
-/

@[expose] public section
namespace LocalPerfectoid.Sparse.Coords

open TauCeti.Huber
noncomputable section

variable {p : ℕ} [Fact p.Prime] {F E : Type*} [NontriviallyNormedField F]
  {A : Coords F p} (M : A.Model) [CommRing E]

include M in
theorem unitBall_outer (s t : Bool) (h : A.ring →+* E)
    (hP : IsUnit (h A.elP)) (hQ : IsUnit (h A.elQ))
    (k : A.extended true →+* E)
    (hk : ∀ (x : A.extended true) (a : A.ring), (x : F) = (a : F) → k x = h a)
    (B : Subring E) (hb : ∀ x : A.ring, ‖x‖ ≤ 1 → h x ∈ B)
    (hx : h (A.elX s) * ↑hP.unit⁻¹ ∈ B)
    (hy : h (A.elY t) * ↑hQ.unit⁻¹ ∈ B) (x : A.extended true) (hball : ‖x‖ ≤ 1) :
    k x ∈ B := by
  let T (y : F) : Prop := ∃ hy : y ∈ A.extended true, k ⟨y,hy⟩ ∈ B
  have hz : T 0 := ⟨(A.extended true).zero_mem, by
    change k 0 ∈ B
    rw [map_zero]
    exact B.zero_mem⟩
  have ha : ∀ u v, T u → T v → T (u+v) := by
    rintro u v ⟨hu, hku⟩ ⟨hv, hkv⟩
    refine ⟨(A.extended true).add_mem hu hv, ?_⟩
    change k (⟨u,hu⟩ + ⟨v,hv⟩) ∈ B
    rw [map_add]
    exact B.add_mem hku hkv
  have H : T (x : F) := by
    obtain ⟨l,hl,he⟩ := (show A.expansion true x.val from x.property)
    rw [← he]
    apply A.of_blocks T hz ha l
    intro i j d
    have Hmem : ((block i j d l).map A.value).sum ∈ A.extended true :=
      ⟨block i j d l, fun u hu => hl u (List.mem_filter.mp hu).1, rfl⟩
    refine ⟨Hmem, A.mapped_bound s t h hP hQ k hk B hb hx hy _ ?_⟩
    exact A.shift_bounded_block M s t l hl (by rw [he]; exact hball) i j d
  obtain ⟨_, h⟩ := H
  exact h

variable [IsUltrametricDist F] [IsTateRing A.ring]

include M in
/-- The outer map agrees with the chart morphism on the sparse subring.
The identity on scalars provides a topologically nilpotent unit on both sides. -/
theorem outer_continuous [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E]
    (s t : Bool) (h : A.ring →+* E) (hc : Continuous h)
    (hP : IsUnit (h A.elP)) (hQ : IsUnit (h A.elQ))
    (hx : IsPowerBounded (h (A.elX s) * ↑hP.unit⁻¹))
    (hy : IsPowerBounded (h (A.elY t) * ↑hQ.unit⁻¹))
    (k : A.extended true →+* E)
    (hk : ∀ (x : A.extended true) (a : A.ring), (x : F) = (a : F) → k x = h a) :
    Continuous k := by
  have := A.uniform M.param
  obtain ⟨B,hB,hb,hx',hy'⟩ := exists_lattice h hc hx hy
  let u : (A.extended true)ˣ :=
    ⟨⟨M.w,A.expansion_scalar true M.mem⟩,
     ⟨M.w⁻¹,A.expansion_scalar true (A.K.inv_mem M.mem)⟩,
     Subtype.ext (mul_inv_cancel₀ M.ne), Subtype.ext (inv_mul_cancel₀ M.ne)⟩
  have hu : IsTopologicallyNilpotent (k u) := by
    rw [hk _ M.unitW rfl]
    exact M.nil_unitW.map hc
  apply continuous_of_bounded_unitBall (A.extended true) k u hu
  apply hB.subset
  rintro _ ⟨x,hx0,rfl⟩
  exact unitBall_outer M s t h hP hQ k hk B
    (fun a ha => hb a (IsPowerBounded.of_norm_le_one ha)) hx' hy' x hx0

/-- Perfectoidness of all four outer charts, for the original Huber topology. -/
theorem Model.perfectoid_outer [CharP F p] [CompleteSpace F]
    (P : PairOfDefinition A.ring) (s t : Bool) :
    (M.data.outer s t).Perfectoid P p := by
  let c := M.data.outer s t
  let h := c.ι P
  obtain ⟨hp,hq,hx,hy⟩ :=
    M.data.outer_bounds s t h (c.isUnit_ι P) (c.isPowerBounded_fraction P)
  have hpq : IsUnit (h (A.elP * A.elQ)) := by rw [map_mul]; exact hp.mul hq
  obtain ⟨k,hk⟩ := A.outer_lift h hpq
  have hc := outer_continuous M s t h (c.continuous_ι P) hp hq hx hy k hk
  have := perfect_extended M true
  let f := Subring.inclusion A.le_outer
  have hf : Continuous f := (show Isometry f from Isometry.of_dist_eq fun _ _ => rfl).continuous
  have : IsTateRing A.polynomials.topologicalClosure := inferInstanceAs (IsTateRing A.ring)
  exact RationalChart.perfectoid_of_finite_factor A.polynomials (A.extended true) c P p f hf
    k hc (fun x => hk _ _ rfl)

end
end LocalPerfectoid.Sparse.Coords
