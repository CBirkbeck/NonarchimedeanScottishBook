module
public import LocalPerfectoid.Questions.Q20.GroupSwan

/-! # Transitivity on geometric fibres via the orbit polynomial -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open Polynomial Function MulSemiringAction

variable {A B E : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing E] [Algebra A E]

variable (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [Algebra.IsInvariant A B G]

/-- Label finitely many candidate witnesses by their exponents.  The
orbit polynomial has invariant coefficients twice over, so the image
of the labelled polynomial is conjugate. -/
theorem conjugate {K : Type} [Field K] (f g : B →+* K)
    (h : f.comp (algebraMap A B) = g.comp (algebraMap A B)) :
    ∃ s : G, ∀ x, f x = g (s • x) := by
  classical
  by_contra! hn
  choose b hb using hn
  let e := Fintype.equivFin G
  let P : B[X] := ∑ s : G, monomial (e s) (b s)
  have hp (s : G) : P.coeff (e s) = b s := by
    simp [P, coeff_monomial, Finsupp.single_apply, Fin.val_inj, e.injective.eq_iff]
  let Q := charpoly G P
  let F := mapRingHom f
  let H := mapRingHom g
  have hQ : Q.map F = Q.map H := by
    ext n m
    rw [coeff_map, coeff_map]
    change ((Q.coeff n).map f).coeff m = ((Q.coeff n).map g).coeff m
    rw [coeff_map, coeff_map]
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (G := G) (A := A)
      ((Q.coeff n).coeff m) (fun s ↦ by
        rw [← AddMonoidAlgebra.coeff_smul_apply]
        exact congrArg (fun y : B[X] ↦ y.coeff m) (smul_coeff_charpoly P n s))
    rw [← ha]
    exact DFunLike.congr_fun h a
  have hz : (Q.map H).eval (F P) = 0 := by
    rw [← hQ, eval_map_apply]
    unfold Q
    rw [eval_charpoly, map_zero]
  unfold Q at hz
  rw [charpoly_eq, Polynomial.map_prod, eval_prod] at hz
  obtain ⟨s, _, hs⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hs
  have hs' : P.map f = (s • P).map g := sub_eq_zero.mp hs
  have hh := congrArg (fun y : K[X] ↦ y.coeff (e s)) hs'
  rw [coeff_map, coeff_map, AddMonoidAlgebra.coeff_smul_apply, hp] at hh
  exact hb s hh

end ScottishTwenty.Vertical
end
