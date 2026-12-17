module

public import LocalPerfectoid.Questions.Q09.BranchUniform

/-! # Simultaneously cutting a finite family of simple roots -/

@[expose] public section

noncomputable section
namespace ScottishNine.Branch
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace Filter Polynomial

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- Compare the saturation of the new chart with that of the old chart.
Only the old topology is used in this lemma. -/
theorem bound_insert [IsUniform A] (U V : Subring A) (ho : IsOpen (U : Set A))
    (hle : U ≤ V) (b : A) (hb : b ∈ V)
    (hV : V ≤ (Algebra.adjoin (powerBoundedSubring A) ({b} : Set A)).toSubring)
    (F : A[X]) (hF : ∀ i, IsPowerBounded (F.coeff i)) {k : ℕ}
    (hk : F.coeff k = 1) (he : F.eval b = 0) (hd : IsUnit (F.derivative.eval b)) :
    ∃ u : A, IsUnit u ∧ ∀ x : A, (∃ m : ℕ, 0 < m ∧ x ^ m ∈ V) → u * x ∈ V := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := simple_root_bound hπ F hF hk b he hd
  obtain ⟨l, hl⟩ := (IsUniform.isBounded_setOf_isPowerBounded (A := A)).exists_pow_mul_subset
    hπ.isTopologicallyNilpotent (ho.mem_nhds U.zero_mem)
  refine ⟨_, (hπ.isUnit.pow l).mul (hπ.isUnit.pow n), ?_⟩
  rintro x ⟨m, hm, hx⟩
  obtain ⟨H, hH⟩ := Algebra.adjoin_mem_exists_aeval (powerBoundedSubring A) b (hV hx)
  obtain ⟨g, hg, heq⟩ := hn x m hm (H.map (algebraMap (powerBoundedSubring A) A))
    (fun i ↦ by rw [coeff_map]; exact mem_powerBoundedSubring.mp (H.coeff i).property)
    (by rwa [eval_map, ← aeval_def])
  rw [mul_assoc, ← heq, eval_eq_sum_range, Finset.mul_sum]
  refine V.sum_mem fun i _ ↦ ?_
  rw [← mul_assoc]
  exact V.mul_mem (hle (hl (Set.mul_mem_mul (Set.mem_singleton _) (hg i)))) (V.pow_mem hb i)

theorem uniform_of_saturation (V : Subring A) (ho : IsOpen (V : Set A))
    (hb : Huber.IsBounded (V : Set A))
    (h : ∃ u : A, IsUnit u ∧ ∀ x : A, (∃ m : ℕ, 0 < m ∧ x ^ m ∈ V) → u * x ∈ V) :
    IsUniform A := by
  obtain ⟨u, hu, hh⟩ := h
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hv := hu.mul hπ.isUnit
  refine isUniform_iff.mpr (((isBounded_singleton (↑hv.unit⁻¹ : A)).mul hb).subset ?_)
  intro x hx
  have ht : IsTopologicallyNilpotent (π * x) := by
    rw [mul_comm]
    exact (show IsPowerBounded x from hx).isTopologicallyNilpotent_mul hπ.isTopologicallyNilpotent
  have hm : u * (π * x) ∈ V := hh _
    (((eventually_gt_atTop 0).and (ht.eventually (ho.eventually_mem V.zero_mem))).exists)
  rw [← mul_assoc] at hm
  exact ⟨_, Set.mem_singleton _, _, hm, by simp only [← mul_assoc, hv.val_inv_mul, one_mul]⟩

variable (P : PairOfDefinition A) (S : Type*) [CommRing S] [Algebra A S]

/-- Insert one numerator using a simple-root relation in the previous
algebraic chart. The denominator need not be a unit in the original ring. -/
theorem uniform_insert_fraction (T : Set A) (s : A) [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) (b : A)
    (F : S[X]) {k : ℕ} (hk : F.coeff k = 1) (he : F.eval (divBy b s) = 0)
    (hd : IsUnit (F.derivative.eval (divBy b s)))
    (hF : letI := P.locUniformSpace T s S hden
          ∀ i, IsPowerBounded (F.coeff i))
    (h : letI := P.locUniformSpace T s S hden
         letI := P.isUniformAddGroup_locUniformSpace T s S hden
         letI := P.isTopologicalRing_locUniformSpace T s S hden
         IsUniform (Completion S)) :
    let d := hden.mono (Set.subset_insert b T)
    letI := P.locUniformSpace (insert b T) s S d
    letI := P.isUniformAddGroup_locUniformSpace (insert b T) s S d
    letI := P.isTopologicalRing_locUniformSpace (insert b T) s S d
    IsUniform (Completion S) := by
  let U := P.locSubring T s S
  let V := P.locSubring (insert b T) s S
  let f : A → S := fun t ↦ divBy t s
  have hsat : ∃ u : S, IsUnit u ∧ ∀ x : S, (∃ m : ℕ, 0 < m ∧ x ^ m ∈ V) → u * x ∈ V := by
    let d := hden
    let _ := P.locUniformSpace T s S d
    have _ := P.isUniformAddGroup_locUniformSpace T s S d
    have _ := P.isTopologicalRing_locUniformSpace T s S d
    have _ := P.isHuberRing_locUniformSpace T s S d
    have hc : Continuous (algebraMap A S) := by
      rw [P.locUniformSpace_toTopologicalSpace]
      exact P.continuous_algebraMap_locTopology T s S d
    have : IsTateRing S := IsTateRing.of_continuous hc
    have : IsUniform S := isUniform_completion_iff.mp h
    have ho : IsOpen (U : Set S) := by
      rw [P.locUniformSpace_toTopologicalSpace]
      exact P.isOpen_locSubring _ _ _ d
    have hb : f b ∈ V := P.divBy_mem_locSubring _ s S (Set.mem_insert b T)
    refine bound_insert U V ho (P.locSubring_mono s S (Set.subset_insert b T))
      (f b) hb ?_ F hF hk he hd
    · let B := Algebra.adjoin (powerBoundedSubring S) ({f b} : Set S)
      have hle : U ≤ B.toSubring := by
        intro x hx
        have hx' : IsPowerBounded x := by
          rw [P.locUniformSpace_toTopologicalSpace]
          exact P.isPowerBounded_of_mem_locSubring _ _ _ d hx
        exact B.algebraMap_mem ⟨_, mem_powerBoundedSubring.mpr hx'⟩
      refine (P.locSubring_le_iff _ s S).mpr ⟨fun _ ha ↦ hle (P.algebraMap_mem_locSubring _ _ _ ha),
        ?_⟩
      rintro t (rfl | ht)
      · exact Algebra.self_mem_adjoin_singleton (powerBoundedSubring S) (f t)
      · exact hle (P.divBy_mem_locSubring _ _ _ ht)
  intro d
  let _ := P.locUniformSpace (insert b T) s S d
  have _ := P.isUniformAddGroup_locUniformSpace (insert b T) s S d
  have _ := P.isTopologicalRing_locUniformSpace (insert b T) s S d
  have _ := P.isHuberRing_locUniformSpace (insert b T) s S d
  have hc : Continuous (algebraMap A S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology _ s S d
  have : IsTateRing S := IsTateRing.of_continuous hc
  apply isUniform_completion_iff.mpr
  refine uniform_of_saturation V ?_ ?_ hsat
  · rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isOpen_locSubring _ _ _ d
  · rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isBounded_locSubring _ _ _ d

variable [IsLocalization.Away (1 : A) S]

/-- Simultaneous cutting only requires a simple integral relation for each
numerator. No condition on common roots or on the joint discriminant. -/
theorem uniform_family [IsUniform A] (T : Finset A)
    (h : ∀ b ∈ T, ∃ (F : A[X]) (k : ℕ), (∀ i, IsPowerBounded (F.coeff i)) ∧
      F.coeff k = 1 ∧ F.eval b = 0 ∧ IsUnit (F.derivative.eval b)) :
    let L := insert (1 : A) (T : Set A)
    let hden := P.hasDenominatorPower_denom_one L S
    letI := P.locUniformSpace L 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace L 1 S hden
    letI := P.isTopologicalRing_locUniformSpace L 1 S hden
    IsUniform (Completion S) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    refine uniform_of_simple_root P (insert 1 ∅) S (X - C 1) ?_ (k := 1) ?_
      1 ?_ ?_ (Set.mem_insert _ _) (by simp)
    · intro i
      rw [coeff_sub, coeff_X, coeff_C]
      apply mem_powerBoundedSubring.mp
      split_ifs <;> simp
    · rw [coeff_sub, coeff_X, coeff_C]; simp
    · simp
    · simp
  | @insert b T _ ih =>
    obtain ⟨F, k, hF, hk, he, hd⟩ := h b (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert, Set.insert_comm]
    let L := insert (1 : A) (T : Set A)
    let d := P.hasDenominatorPower_denom_one L S
    have hb : (divBy b 1 : S) = algebraMap A S b := by
      simpa only [one_mul] using divBy_mul_cancel_left (S := S) b (1 : A)
    refine uniform_insert_fraction P S L 1 d b (F.map (algebraMap A S)) (k := k) ?_ ?_ ?_ ?_
      (ih fun t ht ↦ h _ (Finset.mem_insert_of_mem ht))
    · rw [coeff_map, hk, map_one]
    · rw [hb, eval_map_apply, he, map_zero]
    · rw [hb, derivative_map, eval_map_apply]
      exact hd.map _
    · let _ := P.locUniformSpace L 1 S d
      have _ := P.isTopologicalRing_locUniformSpace L 1 S d
      have hc : Continuous (algebraMap A S) := by
        rw [P.locUniformSpace_toTopologicalSpace]
        exact P.continuous_algebraMap_locTopology _ 1 S d
      intro i
      rw [coeff_map]
      exact (hF i).map_of_isTateRing hc.continuousAt

end ScottishNine.Branch
end
