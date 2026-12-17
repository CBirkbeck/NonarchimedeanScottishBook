module
public import LocalPerfectoid.Questions.Q11.Diagonal

/-! # Power-bounded changes of variables over nonreduced affinoids

An endomorphism of a relative polydisc congruent to the identity modulo
a small scalar on a bounded closed subring is split surjective on that
subring. The Neumann series converges on this fixed bounded subring.
The power-bounded subring of a nonreduced affinoid need not be bounded.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber _root_.MvPowerSeries TauCeti.MvPowerSeries Filter
open scoped Topology
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {T : Type} [NormedCommRing T] [IsUltrametricDist T] [NormedAlgebra K T] [CompleteSpace T]
    {π : K}

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem neumann (hπ : π ≠ 0) (hp : ‖π‖ < 1)
    (S : Subring T) (hs : IsBounded (S : Set T)) (hc : IsClosed (S : Set T))
    (hm : algebraMap K T π ∈ S)
    (ψ : T →ₐ[K] T) (hψ : Continuous ψ) (he : ∀ z ∈ S, π⁻¹ • (z - ψ z) ∈ S)
    {x : T} (hx : x ∈ S) : ∃ z ∈ S, ψ z = x := by
  let z : ℕ → T := Nat.rec x (fun _ a ↦ π⁻¹ • (a - ψ a))
  have hz (n : ℕ) : z n ∈ S := by
    induction n with
    | zero => exact hx
    | succ n ih => exact he _ ih
  let w := fun n ↦ π ^ n • z n
  have hw (n : ℕ) : w n ∈ S := by
    rw [show w n = algebraMap K T π ^ n * z n by simp [w, Algebra.smul_def]]
    exact S.mul_mem (S.pow_mem hm n) (hz n)
  have := IsTateRing.of_normedAlgebra K T
  obtain ⟨t, ht⟩ := IsTateRing.exists_isPseudoUniformizer (A := T)
  obtain ⟨M, hM⟩ := ht.isBounded_iff_forall_norm_le.mp hs
  have hs' : Summable w := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg π) hp).mul_right M)
      (fun n ↦ ?_)
    rw [show w n = π ^ n • z n from rfl, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hM _ (hz n)) (by positivity)
  refine ⟨∑' n, w n, hc.mem_of_tendsto hs'.hasSum
    (Eventually.of_forall fun s ↦ S.sum_mem (fun i _ ↦ hw i)), ?_⟩
  have hψw (n : ℕ) : ψ (w n) = w n - w (n + 1) := by
    change ψ (π ^ n • z n) = π ^ n • z n - π ^ (n + 1) • π⁻¹ • (z n - ψ (z n))
    rw [map_smul, pow_succ, mul_smul, smul_inv_smul₀ hπ, smul_sub, sub_sub_cancel]
  have ht := hs'.hasSum.map ψ hψ
  simp only [Function.comp_def, hψw] at ht
  have hu := hs'.hasSum.sub (hs'.comp_injective (add_left_injective 1)).hasSum
  have h := ht.unique hu
  rw [h, hs'.tsum_eq_zero_add]
  simp only [Function.comp_def]
  rw [add_sub_cancel_right]
  simp [w, z]

omit [CompleteSpace K] [IsUltrametricDist K] [CompleteSpace T] in
theorem divides_closure (hπ : π ≠ 0) (Z : Set T)
    (hm : algebraMap K T π ∈ (Subring.closure Z).topologicalClosure)
    (ψ : T →ₐ[K] T) (hψ : Continuous ψ)
    (he : ∀ z ∈ Z, π⁻¹ • (z - ψ z) ∈ (Subring.closure Z).topologicalClosure) :
    ∀ z ∈ (Subring.closure Z).topologicalClosure,
      π⁻¹ • (z - ψ z) ∈ (Subring.closure Z).topologicalClosure := by
  let S := (Subring.closure Z).topologicalClosure
  have hc := (Subring.closure Z).isClosed_topologicalClosure.preimage
    ((continuous_id.sub hψ).const_smul π⁻¹)
  intro z hz
  refine closure_minimal (s := (Subring.closure Z : Set T)) ?_ hc hz
  intro x hx
  change π⁻¹ • (x - ψ x) ∈ S
  induction hx using Subring.closure_induction with
  | mem x hx => exact he x hx
  | zero => simp
  | one => simp
  | add x y _ _ h k =>
    rw [map_add, add_sub_add_comm, smul_add]
    exact S.add_mem h k
  | neg x _ h =>
    rw [map_neg, ← neg_sub', smul_neg]
    exact S.neg_mem h
  | mul x y hx hy h k =>
    have hy' : ψ y ∈ S := by
      have := S.sub_mem ((Subring.closure Z).le_topologicalClosure hy) (S.mul_mem hm k)
      rwa [← Algebra.smul_def, smul_inv_smul₀ hπ, sub_sub_cancel] at this
    rw [map_mul, show x * y - ψ x * ψ y = x * (y - ψ y) + (x - ψ x) * ψ y by ring, smul_add,
      ← mul_smul_comm, ← smul_mul_assoc]
    exact S.add_mem (S.mul_mem ((Subring.closure Z).le_topologicalClosure hx) k)
      (S.mul_mem h hy')

omit [CompleteSpace K] [IsUltrametricDist K] [CompleteSpace T] in
theorem bounded_closure (K : Type) [NontriviallyNormedField K] [NormedAlgebra K T]
    (Z : Set T) (hb : ∀ z ∈ Z, IsPowerBounded z)
    (hZ : ∀ U ∈ 𝓝 (0 : T), (Z \ U).Finite) :
    IsBounded ((Subring.closure Z).topologicalClosure : Set T) := by
  have := IsTateRing.of_normedAlgebra K T
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := T)
  have hfin := hZ _ (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)
  change IsBounded (closure (Subring.closure Z : Set T))
  apply IsBounded.closure
  apply (isBounded_sup _ _ P.isBounded_ringOfDefinition
    (isBounded_subringClosure hfin (fun x hx ↦ hb x hx.1))).subset
  refine Subring.closure_le.mpr (fun z hz ↦ ?_)
  by_cases h : z ∈ P.ringOfDefinition
  · exact (le_sup_left : P.ringOfDefinition ≤ _ ⊔ Subring.closure (Z \ P.ringOfDefinition)) h
  · exact (le_sup_right : Subring.closure (Z \ P.ringOfDefinition) ≤ P.ringOfDefinition ⊔ _)
      (Subring.subset_closure ⟨hz, h⟩)

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] {m : ℕ}

theorem decay (f : Disc A m) :
    Tendsto (fun d ↦ coeff d f.val) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : MvPowerSeries.IsRestricted (fun _ : Fin m ↦ 1) f.val := f.property
  simpa [MvPowerSeries.IsRestricted] using h

theorem mem_disc (S : Subring (Disc A m)) (hs : IsClosed (S : Set (Disc A m)))
    (hX : ∀ i : Fin m, coord A i ∈ S)
    (f : Disc A m) (hf : ∀ d, algebraMap A (Disc A m) (coeff d f.val) ∈ S) :
    f ∈ S := by
  refine hs.mem_of_tendsto (tendsto_truncFinset_atTop f) (Eventually.of_forall fun s ↦ ?_)
  rw [truncFinset_apply, map_sum]
  refine S.sum_mem fun d _ ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  apply S.mul_mem
  · have h (a : A) : polynomialToRestricted (fun _ : Fin m ↦ 1) (MvPolynomial.C a) =
        algebraMap A (Disc A m) a := Subtype.ext (by simp)
    rw [h]
    exact hf d
  · rw [Finsupp.prod, map_prod]
    refine S.prod_mem fun i _ ↦ ?_
    rw [map_pow, polynomialToRestricted_X]
    exact S.pow_mem (hX i) _

variable [NormedAlgebra K A] [CompleteSpace A]

/-- A power-bounded perturbation of the coordinates by a small scalar
has power-bounded inverse images for all coordinates. -/
theorem contract (hA : IsAffinoidAlgebra K A) (hπ : π ≠ 0) (hp : ‖π‖ < 1)
    (r : Fin m → Disc A m) (hr : ∀ i d, IsPowerBounded (coeff d (r i).val)) :
    ∃ ψ : Disc A m →ₐ[K] Disc A m,
      (∀ a, ψ (algebraMap A _ a) = algebraMap A _ a) ∧
      (∀ i, ψ (coord A i) = coord A i - π • r i) ∧
      ∀ i : Fin m, ∃ z, IsPowerBounded z ∧ ψ z = coord A i := by
  have hT := hA.isRestricted_subring (τ := Fin m)
  have := hA.isNoetherianRing
  have := hT.isNoetherianRing
  let ι := IsScalarTower.toAlgHom K A (Disc A m)
  let F := fun i d ↦ ι (coeff d (r i).val)
  let Z := (Set.range (coord A (m := m)) ∪ {algebraMap K (Disc A m) π}) ∪ ⋃ i, Set.range (F i)
  let S := (Subring.closure Z).topologicalClosure
  have hb : IsBounded (S : Set (Disc A m)) := by
    apply bounded_closure K
    · rintro x ((⟨i, rfl⟩ | h) | h)
      · exact isPowerBounded_X i
      · cases Set.mem_singleton_iff.mp h
        exact hT.isPowerBounded_map (Algebra.ofId K _) (IsPowerBounded.of_norm_le_one hp.le)
      · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.mp h
        exact hT.isPowerBounded_map ι (hr i d)
    intro U hU
    have hf (i : Fin m) : (Set.range (F i) \ U).Finite := by
      have hF : Tendsto (F i) cofinite (𝓝 0) := by
        have h := ((hT.continuous_algHom ι).tendsto 0).comp (decay (r i))
        rw [map_zero] at h
        exact h
      have h : {d | F i d ∉ U}.Finite := hF hU
      exact (h.image (F i)).subset (by rintro x ⟨⟨d, rfl⟩, hx⟩; exact ⟨d, hx, rfl⟩)
    refine (((Set.finite_range (coord A (m := m))).union
      (Set.finite_singleton (algebraMap K (Disc A m) π))).union
      (Set.finite_iUnion hf)).subset ?_
    rintro x ⟨h | h, hx⟩
    · exact Or.inl h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hx⟩)
  have hZ {y} (hy : y ∈ Z) : y ∈ S :=
    (Subring.closure Z).le_topologicalClosure (Subring.subset_closure hy)
  have hm : algebraMap K (Disc A m) π ∈ S := hZ (Or.inl (Or.inr rfl))
  have hc := (Subring.closure Z).isClosed_topologicalClosure
  have hx (i : Fin m) : coord A i ∈ S := hZ (Or.inl (Or.inl ⟨i, rfl⟩))
  have hR (i : Fin m) : r i ∈ S := mem_disc S hc hx (r i)
    fun d ↦ hZ (Or.inr (Set.mem_iUnion.mpr ⟨i, d, rfl⟩))
  let v := fun i ↦ coord A i - π • r i
  have hv (i : Fin m) : IsPowerBounded (v i) := by
    apply hb.isPowerBounded_of_mem
    dsimp [v]
    rw [Algebra.smul_def]
    exact S.sub_mem (hx i) (S.mul_mem hm (hR i))
  let ψ := hA.restrictedLift hT ι hv
  have hm' (a : A) : ψ (algebraMap A _ a) = algebraMap A _ a :=
    hA.restrictedLift_algebraMap hT ι hv a
  have hx' (i : Fin m) : ψ (coord A i) = coord A i - π • r i :=
    hA.restrictedLift_X hT ι hv i
  have hψ := hT.continuous_algHom ψ
  have he : ∀ z ∈ S, π⁻¹ • (z - ψ z) ∈ S := by
    apply divides_closure hπ Z hm ψ hψ
    rintro x ((⟨i, rfl⟩ | h) | h)
    · rw [hx', sub_sub_cancel, inv_smul_smul₀ hπ]
      exact hR i
    · cases Set.mem_singleton_iff.mp h
      rw [ψ.commutes, sub_self, smul_zero]
      exact S.zero_mem
    obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.mp h
    change π⁻¹ • (algebraMap A (Disc A m) _ - ψ (algebraMap A _ _)) ∈ S
    rw [hm', sub_self, smul_zero]
    exact S.zero_mem
  refine ⟨ψ, hm', hx', fun i ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := neumann hπ hp S hb hc hm ψ hψ he (hx i)
  exact ⟨z, hb.isPowerBounded_of_mem hz, he⟩

end ScottishEleven.Refine
end
