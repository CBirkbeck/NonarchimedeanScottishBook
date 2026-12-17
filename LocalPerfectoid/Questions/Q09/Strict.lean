module

public import LocalPerfectoid.Questions.Q09.RootBound
public import TauCeti.RingTheory.Huber.Restricted.OneVariable

/-! # Strictness of multiplication in the branch lemma

The integral left inverse gives a single neighbourhood estimate on all
polynomials, independent of degree. Open additive subgroups are closed,
so the same estimate holds on the restricted algebra by density.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber Filter Topology Pointwise

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

abbrev Disc (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] :=
  ↥(weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight)

abbrev toDisc : A[X] →+* Disc A :=
  eval₂RingHom (weightedC _ isWeightFamily_one_weight) (weightedX _ isWeightFamily_one_weight 0)

abbrev tube (U : OpenAddSubgroup A) : AddSubgroup (Disc A) :=
  weightedNhd _ isWeightFamily_one_weight U.toAddSubgroup

theorem toDisc_mem (U : OpenAddSubgroup A) (f : A[X]) :
    toDisc f ∈ tube U ↔ ∀ i, f.coeff i ∈ U := by
  simp only [tube, mem_weightedNhd, weightMul_one_weight]
  have eq (n : ℕ) : MvPowerSeries.coeff (Finsupp.single 0 n) (toDisc f).val = f.coeff n :=
    coeff_eval₂_weightedC_weightedX _ _ _
  constructor
  · intro h n
    rw [← eq]
    exact h _
  intro h i
  have hi : i = Finsupp.single 0 (i 0) := by
    apply Finsupp.ext
    intro j
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  rw [hi, eq]
  exact h _

variable [IsUniform A] {k : ℕ}

theorem division_bound (P : Polynomial (powerBoundedSubring A)) (hk : P.coeff k = 1)
    (U : OpenAddSubgroup A) :
    ∃ V : OpenAddSubgroup A, ∀ q : A[X],
      (∀ i, (P.map (powerBoundedSubring A).subtype * q).coeff i ∈ V) →
        ∀ i, q.coeff i ∈ U := by
  obtain ⟨W, hW, hWU⟩ := Huber.isBounded_iff.mp (IsUniform.isBounded_powerBoundedSubring (A := A)) _
    (U.isOpen.mem_nhds U.zero_mem)
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  refine ⟨V, fun q hq i ↦ ?_⟩
  by_cases hi : i < q.natDegree + 1
  · let N := q.natDegree + 1
    have hdeg : q.degree < N :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    obtain ⟨w, hw⟩ := weights P N hk
    let t : Fin N := ⟨i, hi⟩
    have he := inverse_coeff P N w (powerBoundedSubring A).subtype
      (P.map (powerBoundedSubring A).subtype * q) t
    rw [inverse_mul P w hw _ q hdeg] at he
    change q.coeff t.val ∈ U
    rw [he]
    apply U.sum_mem
    intro j _
    rw [Finset.mul_sum]
    apply U.sum_mem
    intro d _
    rw [← mul_assoc, mul_comm]
    exact hWU (Set.mul_mem_mul (hV (hq _))
      ((powerBoundedSubring A).mul_mem (w j).property
        ((block P N j.val).adjugate t d).property))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact U.zero_mem

theorem inducing_primitive (P : Polynomial (powerBoundedSubring A)) (hk : P.coeff k = 1) :
    IsInducing (fun f : Disc A ↦ toDisc (P.map (powerBoundedSubring A).subtype) * f) := by
  let a := toDisc (P.map (powerBoundedSubring A).subtype)
  let L : Disc A →+ Disc A := AddMonoidHom.mulLeft a
  change IsInducing L
  have hc : Continuous L := continuous_const.mul continuous_id
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (map_le_iff_le_comap.mp (show Tendsto L (𝓝 0) (𝓝 0) from
    by simpa only [map_zero] using hc.tendsto 0)) ?_
  apply (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).ge_iff.mpr
  intro U _
  obtain ⟨V, hV⟩ := division_bound P hk U
  have ho : IsOpen (tube V : Set (Disc A)) := isOpen_weightedNhd _ V.isOpen
  have hu : IsClosed (tube U : Set (Disc A)) := isClosed_weightedNhd _ U.isOpen
  refine mem_comap.mpr ⟨tube V, ho.mem_nhds (tube V).zero_mem, ?_⟩
  intro f
  refine (denseRange_eval₂RingHom_weightedX isWeightFamily_one_weight).induction_on
    (p := fun f : Disc A ↦ L f ∈ tube V → f ∈ tube U) f ?_ ?_
  · simp only [imp_iff_not_or]
    exact (ho.preimage hc).isClosed_compl.union hu
  intro q
  change toDisc (P.map (powerBoundedSubring A).subtype) * toDisc q ∈ tube V → toDisc q ∈ tube U
  rw [← map_mul, toDisc_mem, toDisc_mem]
  exact hV q

/-- A primitive multiple suffices for strictness. No condition on
the derivative, separatedness or completeness is used here. -/
theorem inducing_linear (P : A[X]) (hP : ∀ i, IsPowerBounded (P.coeff i))
    (hk : P.coeff k = 1) (b : A) (hb : P.eval b = 0) :
    IsInducing (fun f : Disc A ↦ toDisc (X - C b) * f) := by
  let R := powerBoundedSubring A
  obtain ⟨P₀, h₀⟩ := (mem_lifts P (f := R.subtype)).mp ((lifts_iff_coeff_lifts P).mpr
    (fun i ↦ ⟨⟨_, mem_powerBoundedSubring.mpr (hP i)⟩, rfl⟩))
  have hk₀ : P₀.coeff k = 1 := by
    rw [← h₀, coeff_map] at hk
    exact Subtype.ext hk
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot b from hb)
  have hi := inducing_primitive P₀ hk₀
  rw [h₀, hQ, map_mul, mul_comm (toDisc (X - C b))] at hi
  apply IsInducing.of_comp (f := fun f : Disc A ↦ toDisc (X - C b) * f) (g := (toDisc Q * ·))
    (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id)
  simpa only [Function.comp_def, mul_assoc] using hi

end ScottishNine.Branch

namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber Topology

/-- A closed embedding on the actual unit-weight Huber restricted series ring. -/
theorem closed_linear {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [IsUniform A] [CompleteSpace A] [T0Space A]
    {k : ℕ} (P : A[X]) (hP : ∀ i, IsPowerBounded (P.coeff i)) (hk : P.coeff k = 1)
    (b : A) (hb : P.eval b = 0) :
    IsClosedEmbedding (fun f : Disc A ↦ toDisc (X - C b) * f) := by
  let L : Disc A →+ Disc A := AddMonoidHom.mulLeft (toDisc (X - C b))
  have h : IsInducing L := inducing_linear P hP hk b hb
  exact (AddMonoidHom.isUniformInducing_of_isInducing h).isUniformEmbedding.isClosedEmbedding

end ScottishNine.Branch
end
