module

public import LocalPerfectoid.Questions.Q37.GenericSpecialization
public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PDeriv

/-!
# Specialization for the Jacobian of a restricted series algebra

Use the unit-weight topology on the actual restricted series algebra,
including continuity of the partial derivatives in this topology.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtySeven.Horizontal

open TauCeti.Huber Filter Topology MvPowerSeries

/-- The restricted algebra on n coordinates. -/
abbrev Multi (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] (n : ℕ) :=
  ↥(weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set A)) isWeightFamily_one_weight)

variable {A : Type*} [CommRing A] [UniformSpace A] [NonarchimedeanRing A] {n d : ℕ}

/-- The relative partial derivatives in all variables. -/
def partialD (i : Fin n) : Derivation A (Multi A n) (Multi A n) :=
  Derivation.mk'
    { toFun := fun f ↦ ⟨pderiv i f.val, mem_weightedRestrictedSubring.mpr
        ((mem_weightedRestrictedSubring.mp f.property).pderiv_one_weight i)⟩
      map_add' := by
        intro f g
        exact Subtype.ext (map_add (pderiv i) f.val g.val)
      map_smul' := by
        intro a f
        apply Subtype.ext
        simp only [RingHom.id_apply, Algebra.smul_def, algebraMap_weightedRestrictedSubring,
          Subring.coe_mul, coe_weightedC, Derivation.leibniz, pderiv_C,
          mul_zero, add_zero]; rfl }
    (by
      intro f g
      apply Subtype.ext
      change pderiv i (f.val * g.val) =
        f.val * pderiv i g.val + g.val * pderiv i f.val
      exact (pderiv i).leibniz _ _)

theorem partialD_X (i j : Fin n) :
    partialD i (weightedX _ isWeightFamily_one_weight j : Multi A n) =
      if i = j then 1 else 0 := by
  split
  · next h =>
    subst j
    apply Subtype.ext; simp [partialD]
  · next h =>
    apply Subtype.ext; simp [partialD, pderiv_X_of_ne (Ne.symm h)]

theorem continuous_partialD (i : Fin n) :
    Continuous (partialD i : Multi A n → Multi A n) := by
  apply continuous_of_continuousAt_zero (partialD i)
  rw [ContinuousAt, map_zero]
  apply (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff.mpr
  intro U _
  apply (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).eventually_iff.mpr
  refine ⟨U, trivial, fun f hf ↦ mem_weightedNhd.mpr ?_⟩
  intro μ
  have hm := mem_weightedNhd.mp hf (μ + Finsupp.single i 1)
  rw [weightMul_one_weight] at hm ⊢
  rw [show (partialD i f).val = pderiv i f.val from rfl]
  rw [coeff_pderiv, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]
  exact nsmul_mem hm _

variable [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsTateRing A]
  [IsStronglyNoetherian A]

/-- It suffices that one nonempty specialization is finite over the closed
algebra on d chosen coordinates. -/
theorem restricted_rank_bound (P : Ideal (Multi A n)) [P.IsPrime] [CharZero (Multi A n ⧸ P)]
    (L : Fin d → Multi A n)
    (I : Ideal (Algebra.adjoin A (Set.range L)).topologicalClosure)
    (hne : I.map (algebraMap _ (Multi A n ⧸ P)) ≠ ⊤)
    [Module.Finite (Algebra.adjoin A (Set.range L)).topologicalClosure
      ((Multi A n ⧸ P) ⧸ I.map (algebraMap _ (Multi A n ⧸ P)))] :
    n ≤ jacRank P (partialD (A := A)) + d := by
  let _ := isNoetherianRing_of_ringEquiv _ (restrictedMvPowerSeriesCompletionEquiv n A)
  let _ : IsNoetherianRing (Multi A n ⧸ P) := isNoetherianRing_of_surjective _ _
    (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  exact rank_bound_of_specialization P partialD L (weightedX _ isWeightFamily_one_weight)
    partialD_X continuous_partialD P.isClosed_weightedRestrictedSubring_one_weight I hne

/-- In particular one may specialize at an ideal of the coefficient ring.
Finiteness is tested on the special fibre alone. -/
theorem restricted_rank_bound_at (P : Ideal (Multi A n)) [P.IsPrime]
    [CharZero (Multi A n ⧸ P)] (L : Fin d → Multi A n)
    (m : Ideal A) (hne : m.map (algebraMap A (Multi A n ⧸ P)) ≠ ⊤)
    [hfin : Module.Finite (Algebra.adjoin A (Set.range L)).topologicalClosure
      ((Multi A n ⧸ P) ⧸ m.map (algebraMap A (Multi A n ⧸ P)))] :
    n ≤ jacRank P (partialD (A := A)) + d := by
  let C := (Algebra.adjoin A (Set.range L)).topologicalClosure
  let I := m.map (algebraMap A C)
  have he : I.map (algebraMap C (Multi A n ⧸ P)) = m.map (algebraMap A (Multi A n ⧸ P)) := by
    rw [show I = m.map (algebraMap A C) from rfl, Ideal.map_map]
    rfl
  let : Module.Finite C ((Multi A n ⧸ P) ⧸ I.map (algebraMap C (Multi A n ⧸ P))) := by
    rw [he]
    exact hfin
  exact restricted_rank_bound P L I (he ▸ hne)

end ScottishThirtySeven.Horizontal
