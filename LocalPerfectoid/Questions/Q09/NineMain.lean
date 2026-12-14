module

public import LocalPerfectoid.Questions.Q09.NineCoordPolynomial
public import LocalPerfectoid.Questions.Q09.NineSquare
public import LocalPerfectoid.Questions.Q09.NineTensor
public import LocalPerfectoid.Questions.Q09.NineComplete

@[expose] public section

/-! # Problem 9. Finite étale maps need not preserve stable uniformity. -/

namespace ScottishNine

open TrivSqZeroExt

theorem example_bounds :
    ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B),
      Module.Finite A B ∧ Module.Free A B ∧ Algebra.Etale A B ∧
      ∃ π : A, (∀ (T : Finset A) (s : A), Bound π T s) ∧
        (∃ s : B, ¬ Bound (algebraMap A B π) {algebraMap A B π} s) := by
  obtain ⟨R,S,cr,cs,dom,ar,ft,ac,f,N,add,ms,π,x,hp,hf,hx,hd,hi,hm⟩ := exists_polynomial_model
  let : Module R N := Module.compHom N f
  let : Module Rᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let : Module Sᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite S).symm.toRingHom
  let : IsCentralScalar S N := ⟨fun _ _ => rfl⟩
  have hsmul (r : R) (n : N) : r • n = f r • n := rfl
  let A := TrivSqZeroExt R N
  obtain ⟨B,cB,alg,fin,free,et,s,φ,hφ,hs⟩ := exists_tensor_model (N := N) f x hf hx hsmul
  have hdiv (a : R) (m : N) : ∃ j : ℕ, ∃ n : N, a^j • (a • n - m) = 0 := by
    obtain ⟨j,n,he⟩ := hd a m
    refine ⟨j,n,?_⟩
    rw [hsmul,hsmul,map_pow]
    exact he
  refine ⟨A,B,inferInstance,cB,alg,fin,free,et,inl π,positive_bound ℝ π hp hdiv,s,?_⟩
  refine negative_bound φ _ s (f π) x ?_ hs ?_ hi hm
  · exact TrivSqZeroExt.ext (hφ (inl π)).1 (hφ (inl π)).2
  · intro m
    refine ⟨algebraMap A B (inr m), by rw [← map_mul, inr_mul_inr, map_zero], ?_⟩
    exact TrivSqZeroExt.ext ((hφ (inr m)).1.trans (map_zero f)) (hφ (inr m)).2

end ScottishNine

namespace LocalPerfectoid.ScottishBook

/-- Even the version restricted to complete Hausdorff pairs with full plus
rings has a counterexample. -/
theorem problem9_complete : ScottishNine.CompleteCounterexample.{0} := by
  obtain ⟨A,B,ca,cb,alg,hf,hfr,he,π,hA,hB⟩ := ScottishNine.example_bounds
  exact ScottishNine.complete_counterexample_of_bound π hA hB

/-- The unrestricted question as stated for Huber pairs has a negative answer. -/
theorem problem9 : ¬ ScottishBookQuestions.Question9.{0} :=
  ScottishNine.CompleteCounterexample.not_question9 problem9_complete

end LocalPerfectoid.ScottishBook
