module
public import LocalPerfectoid.Questions.Q20.CollisionRing
public import LocalPerfectoid.Questions.Q20.OrbitCompare
public import LocalPerfectoid.Questions.Q20.Geometric
public import LocalPerfectoid.Questions.Q20.FibreExtension

/-! # Geometric points of a ring of equivariant tuples -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function Polynomial

variable {A P Λ : Type} [CommRing A] [CommRing P] [Fintype Λ] [Algebra A P]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G P] [SMulCommClass G A P]
    [Algebra.IsInvariant A P G] [MulAction G Λ]
    (t : Λ → P) (ht : ∀ (g : G) i, g • t i = t (g • i))
    {K : Type} [Field K]

omit [SMulCommClass G A P] [MulAction G Λ] in
include G in
private theorem product_integral : Algebra.IsIntegral A (Λ → P) := by
  have := Algebra.IsInvariant.isIntegral A P G
  have : Algebra.IsIntegral P (Λ → P) := Algebra.IsIntegral.of_finite _ _
  exact Algebra.IsIntegral.trans P

private theorem product_eval (f : (Λ → P) →+* K) :
    ∃ (i : Λ) (g : P →+* K), ∀ z, f z = g (z i) := by
  classical
  let E (i : Λ) : Λ → P := Pi.single i 1
  have hE : ∑ i, f (E i) = 1 := by
    rw [← map_sum, ← map_one f]
    congr 1
    funext i
    simp [E, Finset.sum_apply, Pi.single_apply]
  obtain ⟨i, hi⟩ : ∃ i, f (E i) ≠ 0 := by
    by_contra! h
    simp [h] at hE
  refine ⟨i, f.comp (algebraMap P (Λ → P)), fun z ↦ mul_left_cancel₀ hi ?_⟩
  rw [RingHom.comp_apply, ← map_mul, ← map_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; rfl
  · simp [E, h]

theorem tuple_integral : Algebra.IsIntegral A (tuples A G t) := by
  have := product_integral (A := A) (P := P) (Λ := Λ) G
  exact Algebra.IsIntegral.of_injective (tuples A G t).val Subtype.val_injective

theorem tuple_eval [IsAlgClosed K] (f : tuples A G t →+* K) :
    ∃ (i : Λ) (g : P →+* K), ∀ z, f z = g (z.val i) := by
  let e := (tuples A G t).val.toRingHom
  have hi : Injective e := Subtype.val_injective
  have hint : e.IsIntegral := by
    intro x
    have := product_integral (A := A) (P := P) (Λ := Λ) G
    exact (Algebra.IsIntegral.isIntegral (R := A) x).tower_top
  obtain ⟨r, hr⟩ := e.exists_ringHom_comp_eq_of_isIntegral f hint
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  obtain ⟨i, g, hg⟩ := product_eval r
  exact ⟨i, g, fun z ↦ (DFunLike.congr_fun hr z).symm.trans (hg _)⟩

/-- Two geometric points of the invariant tuple ring which agree on
the base and the root agree everywhere. -/
theorem tuple_eq [IsAlgClosed K] (f g : tuples A G t →+* K)
    (hA : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (he : f (rootsTuple A G t ht) = g (rootsTuple A G t ht)) : f = g := by
  obtain ⟨i, r, hr⟩ := tuple_eval G t f
  obtain ⟨j, s, hs⟩ := tuple_eval G t g
  have h : r.comp (algebraMap A P) = s.comp (algebraMap A P) := by
    refine RingHom.ext fun a ↦ ?_
    simpa only [hr, hs] using! hA a
  obtain ⟨σ, hσ⟩ := Vertical.conjugate G r s h
  rw [hr, hs, rootsTuple_val, hσ, ht] at he
  have hker : Ideal.span {t (σ • i) - t j} ≤ RingHom.ker s :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (by
      rw [map_sub, he, sub_self])))
  refine RingHom.ext fun z ↦ ?_
  rw [hr, hs, hσ, z.property.2]
  have hz : s (z.val (σ • i) - z.val j) = 0 :=
    (Ideal.IsPrime.isRadical (RingHom.ker_isPrime s)) (Ideal.radical_mono hker (z.property.1 _ _))
  rwa [map_sub, sub_eq_zero] at hz

end ScottishTwenty.Ordinary
end
