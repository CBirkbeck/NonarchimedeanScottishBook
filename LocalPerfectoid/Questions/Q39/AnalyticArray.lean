module

public import LocalPerfectoid.Questions.Q39.ArrayTest
public import LocalPerfectoid.Questions.Q39.Divide
public import LocalPerfectoid.Questions.Q39.ZeroExtend
public import LocalPerfectoid.Questions.Q39.ZeroCoh

/-! # From thickened arrays to integral sections modulo powers

For every open presentation subring of power-bounded elements, the
maps from arrays represent all classes and detect vanishing after a
product refinement. In degree zero they commute with reduction.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace
  Center Center.Fibre Center.Fibre.Tuple Inverse
open scoped Integral nonZeroDivisors

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

variable {B : Type} [CommRing B] {R : Subring B} {π : R}
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B] {P : PairOfDefinition B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) (hπ : IsPseudoUniformizer (π : B))
  (ho : IsOpen (R : Set B))

variable {n : ℕ} (hn : n ≠ 0)
  {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
  {f : α → R} {h : β → R} (hf : Admissible f π) (hh : Admissible h π)

def analytic (q : ℕ) : H f π n q →+ (Integral.quotientSheaf hR hP hs π n).H q :=
  (whole _ (analyticMap hR hP hs hπ n (model f hf)) q).comp
    (Tuple.equiv (f := f) (i := model f hf) rfl hπ ho hn q).toAddMonoidHom

theorem analytic_zero {q : ℕ} (z : H f π n q) :
    analytic hR hP hs hπ ho hn hf q z = 0 ↔ EventuallyZero f π n z :=
  (dies_iff_zero hR hP hs hπ ho n q
    (Tuple.equiv (f := f) (i := model f hf) rfl hπ ho hn q z)).symm.trans
    (dies_iff_pull (f := f) (i := model f hf) rfl hπ ho hn z)

omit [IsTateRing B] in
theorem analytic_smul (w : R) {q : ℕ} (z : H f π n q) :
    analytic hR hP hs hπ ho hn hf q (w • z) =
      Sheaf.H.map (Integral.modMult hR hP hs π n w) q (analytic hR hP hs hπ ho hn hf q z) :=
  (congrArg (whole _ (analyticMap hR hP hs hπ n (model f hf)) q)
    (Tuple.equiv_smul (f := f) (i := model f hf) rfl hπ ho hn q w z)).trans
    (whole_multiply hR hP hs hπ n q w _)

theorem analytic_surjective (q : ℕ) (y : (Integral.quotientSheaf hR hP hs π n).H q) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (f : α → R) (hf : Admissible f π)
      (x : H f π n q), analytic hR hP hs hπ ho hn hf q x = y := by
  obtain ⟨⟨I,hg,ha⟩,s,rfl⟩ := representatives hR hP hs hπ ho n q y
  obtain ⟨α,hα,he,f,hf⟩ := Tuple.generators (π := π) ⟨I,hg,ha⟩
  change ideal f = I at hf
  subst I
  let E := Tuple.equiv (i := model f (π := π) ha) (f := f) rfl hπ ho hn q
  exact ⟨α,hα,he,f,ha,E.symm s,congrArg (whole _ (analyticMap hR hP hs hπ n
    (model f ha)) q) (E.apply_symm_apply s)⟩

theorem analytic_pull {q : ℕ} (z : H f π n q) :
    analytic hR hP hs hπ ho hn (admissible_product f h hf hh) q (pullClasses f h π n q z) =
      analytic hR hP hs hπ ho hn hf q z := by
  let i := model f hf
  let j := model (combine f h) (admissible_product f h hf hh)
  have e : j ≤ i := ⟨model h hh,Model.ext (span_combine f h)⟩
  refine (congrArg (whole _ (analyticMap hR hP hs hπ n j) q)
    (Tuple.equiv_pull (f := f) (h := h) (i := i) (j := j) rfl hπ ho hn rfl e q z)).trans ?_
  exact Inverse.whole_comp_of_eq _ _ (restrictMap n hπ ho e)
    (analyticMap hR hP hs hπ n j) (c := analyticMap hR hP hs hπ n i)
    ((projections hπ ho).factor (i := OrderDual.toDual i) (j := OrderDual.toDual j) e)
    (cocone_compat hR hP hs hπ ho n (i := OrderDual.toDual i) (j := OrderDual.toDual j) e) q _

omit [IsTateRing B] in
theorem analytic_reduce_zero (z : closed f 1) :
    analytic hR hP hs hπ ho hn hf 0 (reduceClass f π n 0 z) =
      Sheaf.H.map (Integral.reduce hR hP hs (π^n)) 0 (Integral.toZero hR hP hs hπ f hf z) :=
  letI := Tuple.ordering α
  let hfg : ideal f = (model f hf).I := rfl
  Tuple.whole_reduceClass hfg hf n (Tuple.bijective hfg hπ ho hn) (Tuple.cover hfg hπ ho)
    (Tuple.acyclic hfg hπ ho hn) hR hP hs hπ z

end ScottishThirtyNine.Charts.Thick
end
