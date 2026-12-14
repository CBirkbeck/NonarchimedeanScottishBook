module

public import LocalPerfectoid.Questions.Q20.TwentyDescent
public import LocalPerfectoid.Questions.Q20.TwentyDescentCoefficient

/-!
# Frobenius lifts after a nonsplit equation

An auxiliary faithful reduced integral extension R of B is allowed.
The evaluation of a tuple takes place first in R. Its return to B is
a conclusion of the theorem, proved by the coefficient and conductor
arguments. No evaluation of fixed tuples into B is assumed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision

private theorem factor_ring {D E F : Type} [CommRing D] [CommRing E] [CommRing F]
    (i : E →+* F) (f : D →+* F) (hi : Function.Injective i)
    (h : ∀ x, ∃ y, i y = f x) :
    ∃ g : D →+* E, ∀ x, i (g x) = f x := by
  choose g hg using h
  let j : D →+* E := {
    toFun := g
    map_zero' := hi (by rw [hg,map_zero,map_zero])
    map_one' := hi (by rw [hg,map_one,map_one])
    map_add' := fun x y ↦ hi (by rw [hg,map_add,map_add,hg,hg])
    map_mul' := fun x y ↦ hi (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨j,hg⟩

variable {p : ℕ} [Fact p.Prime] {A B P R ι G : Type} [CommRing A] [CommRing B]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [Algebra A B]
    [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Fintype ι] [Group G] [Fintype G] [MulAction G ι] [MulSemiringAction G P]
    [CommRing R] [Algebra B R] [Algebra.IsIntegral B R] [IsReduced R]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Sufficient data over a splitting cover for one element. The map e on
the full product can land upstairs in an auxiliary integral extension.
Only the invariant elements of the coefficient ring must evaluate in B. -/
theorem presentation_of_cover (v : PseudoUniformizerRoots p A) (b : plus A B)
    (hs : SwanSeminormal B) (hf : ∀ (q : Ideal B) [q.IsPrime], PerfectField q.ResidueField)
    (C : Subalgebra P (ι → P)) [MulSemiringAction G (plus P C)]
    (ha : AlgebraicApproximation p (powerBoundedSubring P)) (hc : Split.SquareCube C)
    (s : powerBoundedSubring A →+* powerBoundedSubring P) (hint : s.IsIntegral)
    (hv : IsPseudoUniformizer (s (v.rootPB 0) : P))
    (hfix : ∀ a, ∀ g : G, MulSemiringAction.toRingHom G (plus P C) g
      (parameter C (s a)) = parameter C (s a))
    (x : FixedPoints.subring (plus P C) G)
    (heq : ∀ y : FixedPoints.subring (plus P C) G, ∀ (g : G) i,
      g • y.val.val.val i = y.val.val.val (g • i))
    (hcol : ∀ y : FixedPoints.subring (plus P C) G, ∀ i j,
      y.val.val.val i - y.val.val.val j ∈
      (Ideal.span {x.val.val.val i - x.val.val.val j}).radical)
    (hinj : Function.Injective (algebraMap B R)) (e : (ι → P) →+* R)
    (he : ∀ a : P, (∀ g : G, g • a = a) → e (fun _ ↦ a) ∈ (algebraMap B R).range)
    (hes : ∀ a, e (fun _ ↦ (s a : P)) = algebraMap B R (algebraMap (powerBoundedSubring A) B a))
    (hb : e x.val.val.val = algebraMap B R b.val) : HasPresentation p v b := by
  let D := FixedPoints.subring (plus P C) G
  let i := (algebraMap B R).comp (plus A B).val.toRingHom
  let j := (e.comp C.val.toRingHom).comp (plus P C).val.toRingHom
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext (hinj h)
  let τ := algebraMap (powerBoundedSubring P) (plus P C)
  have hj : j.comp (τ.comp s) =
      (algebraMap B R).comp (algebraMap (powerBoundedSubring A) B) :=
    RingHom.ext hes
  have hτ : (τ.comp s).IsIntegral :=
    RingHom.IsIntegral.trans _ _ hint (fun y ↦ integralClosure.isIntegral y)
  have hpre (y : D) : ∃ a : plus A B, i a = (j.comp D.subtype) y := by
    obtain ⟨a,ha'⟩ := descend_equivariant hinj hs hf e he _ _ _ hb (heq x) (heq y) (hcol y)
    have ha'' : IsIntegral (powerBoundedSubring A) a := by
      apply RingHom.IsIntegralElem.of_map hinj
      rw [← hj,ha']
      exact (hτ y.val).map j
    exact ⟨⟨a,ha''⟩,ha'⟩
  obtain ⟨f,hf'⟩ := factor_ring i (j.comp D.subtype) hi hpre
  refine HasPresentation.mk C ha hc s hv hfix f (hi ?_) x (hi ?_)
  · rw [hf']
    exact hes (v.rootPB 0)
  · rw [hf']
    exact hb

end ScottishTwenty.Descent
