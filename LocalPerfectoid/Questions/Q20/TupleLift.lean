module
public import LocalPerfectoid.Questions.Q20.TuplePoints
public import LocalPerfectoid.Questions.Q20.GeometricLift

/-! # Evaluating invariant collision tuples in any Swan algebra

The splitting ring can be integral without being flat or finite. Every
geometric point of the one-root algebra extends by choosing one of the
roots in the given factorization. Collision compatibility guarantees
uniqueness. This gives a subintegral map and its full lifting property.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function Polynomial

variable {A P Λ : Type} [CommRing A] [CommRing P] [Fintype Λ] [Algebra A P]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G P] [SMulCommClass G A P]
    [Algebra.IsInvariant A P G] [MulAction G Λ]
    (hi : Injective (algebraMap A P))
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (F : A[X]) (t : Λ → P) (ht : ∀ (g : G) i, g • t i = t (g • i))
    (hr : ∀ i, aeval (t i) F = 0)
    (hs : ∃ j : Fin F.natDegree → Λ,
      F.map (algebraMap A P) = ∏ i : Fin F.natDegree, (X - C (t (j i))))

omit [Fintype Λ] in
include hi hs in
private theorem root_value {K : Type} [Field K] [IsAlgClosed K] (f : AdjoinRoot F →+* K) :
    ∃ g : tuples A G t →+* K, g.comp (algebraMap A _) = f.comp (AdjoinRoot.of F) ∧
      g (rootsTuple A G t ht) = f (AdjoinRoot.root F) := by
  have := Algebra.IsInvariant.isIntegral A P G
  obtain ⟨r, hr⟩ := (algebraMap A P).exists_ringHom_comp_eq_of_isIntegral
    (f.comp (AdjoinRoot.of F)) (fun _ ↦ Algebra.IsIntegral.isIntegral _)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  obtain ⟨j, hj⟩ := hs
  have h : eval (f (AdjoinRoot.root F)) (F.map (r.comp (algebraMap A P))) = 0 := by
    rw [hr, eval_map, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  rw [← map_map, hj, Polynomial.map_prod, eval_prod] at h
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
    sub_eq_zero] at hi
  let e := Pi.evalRingHom (fun _ : Λ ↦ P) (j i)
  refine ⟨(r.comp e).comp (tuples A G t).val.toRingHom, ?_, hi.symm⟩
  exact RingHom.ext fun a ↦ DFunLike.congr_fun hr a

include hi hf hr hs

/-- The one-root algebra maps subintegrally into the invariant tuples. -/
theorem tuple_subintegral :
    ∃ e : AdjoinRoot F →ₐ[A] tuples A G t,
      e (AdjoinRoot.root F) = rootsTuple A G t ht ∧ Subintegral e.toRingHom := by
  let E := tuples A G t
  let y := rootsTuple A G t ht
  have hy : aeval y F = 0 := by
    apply Subtype.ext
    funext i
    let j := (Pi.evalAlgHom A (fun _ : Λ ↦ P) i).comp E.val
    change j (aeval y F) = 0
    rw [← aeval_algHom_apply]
    exact hr i
  let e := AdjoinRoot.liftAlgHom F (Algebra.ofId A E) y hy
  have he : e (AdjoinRoot.root F) = y := AdjoinRoot.liftAlgHom_root ..
  have : Algebra.IsIntegral A E := tuple_integral G t
  refine ⟨e, he, subintegral_of_points e hf ?_ ?_⟩
  · intro K _ _ f
    obtain ⟨g, hg, hg'⟩ := root_value G hi F t ht hs f
    refine ⟨g, AdjoinRoot.ringHom_ext ?_ ?_⟩
    · refine RingHom.ext fun a ↦ ?_
      change g (e (AdjoinRoot.of F a)) = f (AdjoinRoot.of F a)
      rw [← AdjoinRoot.algebraMap_eq, e.commutes]
      exact DFunLike.congr_fun hg a
    · change g (e (AdjoinRoot.root F)) = _
      rw [he]
      exact hg'
  intro K _ _ f g h
  apply tuple_eq G t ht
  · intro a
    rw [← e.commutes]
    exact DFunLike.congr_fun h _
  change f y = g y
  rw [← he]
  exact DFunLike.congr_fun h _

/-- Prescribe the value of the root tuple in an arbitrary Swan algebra,
including a nonseparated one. No topology on that algebra is used. -/
theorem tuple_lift {B : Type} [CommRing B] [Algebra A B] (hB : SwanSeminormal B)
    (b : B) (hb : aeval b F = 0) :
    ∃ e : tuples A G t →ₐ[A] B, e (rootsTuple A G t ht) = b := by
  obtain ⟨j, hj, hsub⟩ := tuple_subintegral G hi hf F t ht hr hs
  let f := AdjoinRoot.liftAlgHom F (Algebra.ofId A B) b hb
  obtain ⟨e, he⟩ := Subintegral.algebra_lift hsub hB f
  exact ⟨e, by rw [← hj, he]; exact AdjoinRoot.liftAlgHom_root ..⟩

end ScottishTwenty.Ordinary
end
