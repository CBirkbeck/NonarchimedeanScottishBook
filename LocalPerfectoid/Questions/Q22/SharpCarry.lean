module

public import LocalPerfectoid.Shared.FiniteReflection

/-!
# The carry of a sum under sharp

The entire family of binomial correction terms is divisible by `p` in the
specified subring of functions. The remaining error is bounded at any requested
precision. No cancellation by `p` is needed.
-/

public section

open TauCeti.Huber TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt

namespace LocalPerfectoid.ScottishBook

private theorem binomial_carry {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    (a b : R) (m : ℕ) :
    (p : R) ∣ (a + b) ^ (p ^ m) - (a ^ (p ^ m) + b ^ (p ^ m)) := by
  let J := Ideal.span {(p : R)}
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  by_cases h : Subsingleton (R ⧸ J)
  · exact h.elim _ _
  have := not_subsingleton_iff_nontrivial.mp h
  have hzero : Ideal.Quotient.mk J (p : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_natCast] at hzero
  have : CharP (R ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hzero
  simp only [map_pow, map_add]
  exact add_pow_char_pow (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b) p m

/-- Sharp of a binary sum differs from the sum of the sharps by a multiple
of `p` in `W`, up to a power-bounded error scaled by `p ^ (m + 1)`. -/
theorem sharpCarry {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]
    {I : Type*} (W : Subring (I → B)) (x y : I → uniformTilt p B)
    (hx : ∀ i, x i ∈ plusSubring p (isRingOfIntegralElements_powerBoundedSubring B))
    (hy : ∀ i, y i ∈ plusSubring p (isRingOfIntegralElements_powerBoundedSubring B))
    (hxW : ∀ m, (fun i ↦ coeff p B m (x i)) ∈ W)
    (hyW : ∀ m, (fun i ↦ coeff p B m (y i)) ∈ W)
    (m : ℕ) :
    ∃ e ∈ W, ∃ r : I → powerBoundedSubring B, ∀ i,
      coeff p B 0 (x i + y i) - coeff p B 0 (x i) - coeff p B 0 (y i) =
        (p : B) * e i + (p : B) ^ (m+1) * r i := by
  let a : W := ⟨_, hxW m⟩
  let b : W := ⟨_, hyW m⟩
  obtain ⟨e, he⟩ := binomial_carry (p := p) a b m
  have app (i : I) : ∃ r : powerBoundedSubring B, coeff p B 0 (x i + y i) -
      (coeff p B m (x i) + coeff p B m (y i)) ^ (p ^ m) = (p : B) ^ (m+1) * r := by
    let z : Fin 2 → uniformTilt p B := fun j ↦ if j = 0 then x i else y i
    have hz (j) : z j ∈ plusSubring p (isRingOfIntegralElements_powerBoundedSubring B) := by
      unfold z
      split
      · exact hx i
      · exact hy i
    simpa [Fin.sum_univ_two, z] using sharp_sum_approx z hz m
  choose r hr using app
  refine ⟨e.val, e.property, r, fun i ↦ ?_⟩
  have he' := congrFun (congrArg W.subtype he) i
  simp only [map_sub, map_pow, map_add, map_mul, map_natCast, Subring.subtype_apply,
    Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply] at he'
  change (coeff p B m (x i) + coeff p B m (y i)) ^ (p ^ m) -
    (coeff p B m (x i) ^ (p ^ m) + coeff p B m (y i) ^ (p ^ m)) = (p : B) * e.val i at he'
  have h (z : uniformTilt p B) : coeff p B m z ^ (p ^ m) = coeff p B 0 z := by
    simpa only [zero_add] using coeff_pow_p_pow z 0 m
  rw [h, h] at he'
  rw [sub_sub, add_comm ((p : B) * e.val i), ← he', ← hr i, sub_add_sub_cancel]

end LocalPerfectoid.ScottishBook
