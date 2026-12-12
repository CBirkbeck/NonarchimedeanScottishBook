module

public import TauCeti.RingTheory.Huber.DenseSubmodule
public import TauCeti.RingTheory.Huber.Uniform
public import Mathlib.Topology.Algebra.UniformConvergence
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Problem 22. A criterion for finiteness using bounded families

Given a continuous map of complete Hausdorff uniform Tate rings, module finiteness is
equivalent to uniform approximability of bounded families by sums of simple tensors.
It suffices to approximate the single family of all power-bounded elements at one scale.

The proof uses the Tate open mapping theorem in the forward direction. In the converse
direction the coefficient vectors of a simultaneous approximation are bounded. Iterating
the resulting error map on the unit ball therefore gives summable correction terms.
-/

@[expose] public section
open Filter Topology TauCeti.Huber
open scoped Uniformity Pointwise

namespace LocalPerfectoid.ScottishBook

universe u v w

/-- Density of finite sums of simple tensors in the space of bounded families,
expressed explicitly using neighbourhoods for uniform convergence. -/
def FamilyDensity (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] [Algebra A B] (I : Type w) : Prop :=
  ∀ y : I → B, IsBounded (Set.range y) → ∀ U ∈ 𝓝 (0 : B),
    ∃ (n : ℕ) (g : Fin n → B) (a : I → Fin n → A),
      (∀ j, IsBounded (Set.range (fun i ↦ a i j))) ∧
        ∀ i, y i - Fintype.linearCombination A g (a i) ∈ U

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  [Algebra A B] [ContinuousSMul A B] [CompleteSpace A] [T2Space B]

/-- A finite generating family lifts any bounded family with bounded coefficients. -/
theorem bounded_lift_of_span [IsUniform A] [CompleteSpace B]
    {n : ℕ} (g : Fin n → B) (hspan : Submodule.span A (Set.range g) = ⊤)
    {I : Type w} (y : I → B) (hy : IsBounded (Set.range y)) :
    ∃ a : I → Fin n → A, (∀ j, IsBounded (Set.range (fun i ↦ a i j))) ∧
      ∀ i, Fintype.linearCombination A g (a i) = y i := by
  let _ : (𝓤 B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let F := Fintype.linearCombination A g
  let W := Set.univ.pi (fun _ : Fin n ↦ (powerBoundedSubring A : Set A))
  have hW : W ∈ 𝓝 (0 : Fin n → A) :=
    set_pi_mem_nhds Set.finite_univ fun i _ ↦
      (isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem
  have hFW : F '' W ∈ 𝓝 (0 : B) := by
    have h := (IsTateRing.isOpenMap_linearCombination g hspan).image_mem_nhds hW
    rwa [map_zero] at h
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hπ' := IsPseudoUniformizer.map (continuous_algebraMap A B) hπ
  obtain ⟨N, hN⟩ := hy.exists_pow_mul_subset hπ'.isTopologicallyNilpotent hFW
  let c := (hπ.isUnit.pow N).unit
  have he (i : I) : ∃ z ∈ W, F z = (c : A) • y i := by
    change (c : A) • y i ∈ F '' W
    rw [Algebra.smul_def]
    change algebraMap A B (π ^ N) * y i ∈ F '' W
    rw [map_pow]
    exact hN (Set.mul_mem_mul rfl (Set.mem_range_self i))
  choose z hz hz' using he
  refine ⟨fun i ↦ (↑c⁻¹ : A) • z i, ?_, ?_⟩
  · intro j
    refine ((isBounded_singleton (↑c⁻¹ : A)).mul
      (IsUniform.isBounded_powerBoundedSubring (A := A))).subset ?_
    rintro _ ⟨i, rfl⟩
    exact Set.mul_mem_mul rfl (Set.mem_univ_pi.mp (hz i) j)
  · intro i
    change F ((↑c⁻¹ : A) • z i) = y i
    rw [map_smul, hz', smul_smul, show (↑c⁻¹ : A) * ↑c = 1 from c.inv_val, one_smul]

theorem familyDensity_of_finite [IsUniform A] [CompleteSpace B] (h : Module.Finite A B)
    (I : Type w) : FamilyDensity A B I := by
  intro y hy U hU
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := A) (M := B)
  obtain ⟨a, ha, he⟩ := bounded_lift_of_span g hg y hy
  exact ⟨n, g, a, ha, fun i ↦ by rw [he, sub_self]; exact mem_of_mem_nhds hU⟩

omit [IsUniformAddGroup B] in
/-- Construct a convergent series of lifts for each element of the unit ball. -/
private theorem lift_of_step [IsUniform B]
    {π : A} (hπ : IsPseudoUniformizer π)
    {n : ℕ} (g : Fin n → B) (a : powerBoundedSubring B → Fin n → A)
    (ha : ∀ j, IsBounded (Set.range (fun i ↦ a i j)))
    (err : powerBoundedSubring B → powerBoundedSubring B)
    (he : ∀ b : powerBoundedSubring B,
      (b : B) - Fintype.linearCombination A g (a b) = π • (err b : B))
    (b : powerBoundedSubring B) :
    ∃ z, Fintype.linearCombination A g z = (b : B) := by
  let F := Fintype.linearCombination A g
  let r : ℕ → powerBoundedSubring B := fun k ↦ err^[k] b
  let x : ℕ → Fin n → A := fun k ↦ π ^ k • a (r k)
  have hx : Summable x := by
    apply Pi.summable.mpr
    intro j
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    exact (ha j).tendsto_mul (a := fun k : ℕ ↦ π ^ k) (b := fun k ↦ a (r k) j)
      hπ.isTopologicallyNilpotent (Eventually.of_forall fun k ↦ Set.mem_range_self (r k))
  let y : ℕ → B := fun k ↦ π ^ k • (r k : B)
  have hy : Tendsto y atTop (𝓝 0) := by
    have hπ' := IsPseudoUniformizer.map (continuous_algebraMap A B) hπ
    simp only [y, Algebra.smul_def, map_pow]
    exact IsUniform.isBounded_powerBoundedSubring.tendsto_mul
      (a := fun k : ℕ ↦ (algebraMap A B π)^k) (b := fun k ↦ (r k : B))
      hπ'.isTopologicallyNilpotent (Eventually.of_forall fun k ↦ (r k).property)
  have htel (k : ℕ) : F (x k) = y k - y (k+1) := by
    have hr : r (k+1) = err (r k) := Function.iterate_succ_apply' _ _ _
    simp only [x, y, hr, map_smul, pow_succ, mul_smul, ← he, ← smul_sub, sub_sub_cancel]
    rfl
  have hF : Continuous F := by
    simp only [F, show (fun z ↦ Fintype.linearCombination A g z) =
      (fun z ↦ ∑ j, z j • g j) from funext (Fintype.linearCombination_apply _ _)]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  refine ⟨∑' k, x k, tendsto_nhds_unique (hF.continuousAt.tendsto.comp hx.hasSum.tendsto_sum_nat) ?_⟩
  simp only [Function.comp_def, map_sum, htel, Finset.sum_range_sub']
  have hy0 : y 0 = (b : B) := by simp [y, r]
  simpa only [hy0, sub_zero] using (tendsto_const_nhds (x := y 0)).sub hy

omit [IsUniformAddGroup B] in
/-- One bounded family, even at the single scale of a pseudouniformiser, suffices. -/
theorem finite_of_unitBall_approx [IsUniform B]
    {π : A} (hπ : IsPseudoUniformizer π)
    {n : ℕ} (g : Fin n → B) (a : powerBoundedSubring B → Fin n → A)
    (ha : ∀ j, IsBounded (Set.range (fun i ↦ a i j)))
    (he : ∀ b : powerBoundedSubring B, ∃ r : powerBoundedSubring B,
      (b : B) - Fintype.linearCombination A g (a b) = π • (r : B)) :
    Module.Finite A B := by
  choose err herr using he
  let F := Fintype.linearCombination A g
  refine Module.Finite.of_surjective F ?_
  intro y
  have hπ' := IsPseudoUniformizer.map (continuous_algebraMap A B) hπ
  have hmem : (powerBoundedSubring B : Set B) ∈ 𝓝 (0 : B) :=
    (isOpen_powerBoundedSubring B).mem_nhds (powerBoundedSubring B).zero_mem
  obtain ⟨N, hN⟩ := (isBounded_singleton y).exists_pow_mul_subset
    hπ'.isTopologicallyNilpotent hmem
  let c := (hπ.isUnit.pow N).unit
  have hc : (c : A) • y ∈ powerBoundedSubring B := by
    rw [Algebra.smul_def]
    change algebraMap A B (π ^ N) * y ∈ _
    rw [map_pow]
    exact hN (Set.mul_mem_mul rfl rfl)
  obtain ⟨z,hz⟩ := lift_of_step hπ g a ha err herr ⟨_,hc⟩
  change F z = (c : A) • y at hz
  exact ⟨(↑c⁻¹ : A) • z, by rw [map_smul, hz, smul_smul,
    show (↑c⁻¹ : A) * ↑c = 1 from c.inv_val, one_smul]⟩

omit [IsUniformAddGroup B] in
/-- It suffices to test families indexed by the power-bounded elements of the target. -/
theorem finite_of_familyDensity [IsUniform B]
    (h : FamilyDensity A B (powerBoundedSubring B)) : Module.Finite A B := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let c := hπ.isUnit.unit
  let U := (fun b : B ↦ (↑c⁻¹ : A) • b) ⁻¹' (powerBoundedSubring B : Set B)
  have hU : U ∈ 𝓝 (0 : B) := by
    apply ((isOpen_powerBoundedSubring B).preimage
      (continuous_const.smul continuous_id)).mem_nhds
    change (↑c⁻¹ : A) • (0 : B) ∈ powerBoundedSubring B
    rw [smul_zero]
    exact (powerBoundedSubring B).zero_mem
  obtain ⟨n,g,a,ha,he⟩ := h (fun i ↦ (i : B))
    (IsUniform.isBounded_powerBoundedSubring.subset
      (Set.range_subset_iff.mpr fun i ↦ i.property)) U hU
  refine finite_of_unitBall_approx hπ g a ha fun i ↦ ?_
  let y := (i : B) - Fintype.linearCombination A g (a i)
  refine ⟨⟨(↑c⁻¹ : A) • y, he i⟩, ?_⟩
  change y = (c : A) • (↑c⁻¹ : A) • y
  rw [smul_smul, show (↑c : A) * ↑c⁻¹ = 1 from c.val_inv, one_smul]

/-- Finiteness of a morphism of complete Hausdorff uniform Tate rings is detected by
uniform density of finite sums of simple tensors for all bounded families. -/
theorem finite_iff_familyDensity [IsUniform A] [IsUniform B] [CompleteSpace B] :
    Module.Finite A B ↔ ∀ I : Type v, FamilyDensity A B I :=
  ⟨familyDensity_of_finite, fun h ↦ finite_of_familyDensity (h _)⟩


section Tensor
open TensorProduct

/-- Bounded families, with the subspace topology from uniform convergence. -/
def boundedFamilies (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [Algebra R S] (I : Type w) :
    Submodule R (UniformFun I S) where
  carrier := {y | IsBounded (Set.range (UniformFun.toFun y))}
  zero_mem' := isBounded_singleton_zero.subset (Set.range_subset_iff.mpr fun _ ↦ rfl)
  add_mem' := by
    intro a b ha hb
    exact (IsBounded.add ha hb).subset (Set.range_subset_iff.mpr fun i ↦
      Set.add_mem_add (Set.mem_range_self i) (Set.mem_range_self i))
  smul_mem' := by
    intro c y hy
    refine ((isBounded_singleton (algebraMap R S c)).mul hy).subset
      (Set.range_subset_iff.mpr fun i ↦ ?_)
    change c • UniformFun.toFun y i ∈ _
    rw [Algebra.smul_def]
    exact Set.mul_mem_mul rfl (Set.mem_range_self i)

variable (A B) (I : Type w)

omit [IsUniformAddGroup A] [IsUniformAddGroup B] [IsTateRing B] [CompleteSpace A] [T2Space B] in
theorem bounded_simpleTensor (a : boundedFamilies A A I) (b : B) :
    UniformFun.ofFun (fun i ↦ UniformFun.toFun a.val i • b) ∈ boundedFamilies A B I := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have h : IsBounded (Set.range (UniformFun.toFun a.val)) := a.property
  have h' := h.image_of_isPseudoUniformizer hπ (continuous_algebraMap A B).continuousAt
  refine (h'.mul (isBounded_singleton b)).subset (Set.range_subset_iff.mpr fun i ↦ ?_)
  change UniformFun.toFun a.val i • b ∈ _
  rw [Algebra.smul_def]
  exact Set.mul_mem_mul (Set.mem_image_of_mem _ (Set.mem_range_self i)) rfl

/-- The algebraic tensor map sending a pure tensor to its coordinatewise scalar product. -/
noncomputable def familyTensor :
    (boundedFamilies A A I ⊗[A] B) →ₗ[A] boundedFamilies A B I :=
  TensorProduct.lift (LinearMap.mk₂ A
    (fun a b ↦ ⟨_, bounded_simpleTensor A B I a b⟩)
    (fun a a' b ↦ Subtype.ext <| UniformFun.toFun.injective <|
      funext fun i ↦ add_smul (UniformFun.toFun a.val i) (UniformFun.toFun a'.val i) b)
    (fun c a b ↦ Subtype.ext <| UniformFun.toFun.injective <|
      funext fun i ↦ mul_smul c (UniformFun.toFun a.val i) b)
    (fun a b b' ↦ Subtype.ext <| UniformFun.toFun.injective <|
      funext fun i ↦ smul_add (UniformFun.toFun a.val i) b b')
    (fun c a b ↦ Subtype.ext <| UniformFun.toFun.injective <|
      funext fun i ↦ smul_comm (UniformFun.toFun a.val i) c b))

omit [IsUniformAddGroup A] [IsUniformAddGroup B] [IsTateRing B] [CompleteSpace A] [T2Space B] in
theorem familyTensor_eval {n : ℕ} (a : Fin n → boundedFamilies A A I) (b : Fin n → B)
    (i : I) :
    UniformFun.toFun (familyTensor A B I (∑ j, a j ⊗ₜ[A] b j)).val i =
      Fintype.linearCombination A b (fun j ↦ UniformFun.toFun (a j).val i) := by
  let ev : boundedFamilies A B I →+ B :=
    ⟨⟨fun f ↦ UniformFun.toFun f.val i, rfl⟩, fun _ _ ↦ rfl⟩
  change ev (familyTensor A B I _) = _
  rw [map_sum, map_sum, Fintype.linearCombination_apply]
  rfl

omit [IsUniformAddGroup A] [IsTateRing B] [CompleteSpace A] [T2Space B] in
theorem familyDensity_of_denseRange (h : DenseRange (familyTensor A B I)) :
    FamilyDensity A B I := by
  intro y hy U hU
  let t : boundedFamilies A B I := ⟨UniformFun.ofFun y, hy⟩
  let V := {f : UniformFun I B | ∀ i, UniformFun.toFun f i ∈ U}
  have hV : V ∈ 𝓝 (0 : UniformFun I B) := UniformFun.hasBasis_nhds_zero.mem_of_mem hU
  have hW : (fun z : boundedFamilies A B I ↦ t.val - z.val) ⁻¹' V ∈ 𝓝 t := by
    exact (continuous_const.sub continuous_subtypeVal).continuousAt.preimage_mem_nhds
      (by simpa using hV)
  obtain ⟨_,hw,x,rfl⟩ := mem_closure_iff_nhds.mp (h t) _ hW
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  refine ⟨n, b, fun i j ↦ UniformFun.toFun (a j).val i, fun j ↦ (a j).property, fun i ↦ ?_⟩
  rw [← familyTensor_eval A B I a b i]
  exact hw i

theorem familyTensor_surjective_of_finite [IsUniform A] [CompleteSpace B]
    (h : Module.Finite A B) : Function.Surjective (familyTensor A B I) := by
  intro y
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := A) (M := B)
  obtain ⟨a,ha,he⟩ := bounded_lift_of_span g hg (UniformFun.toFun y.val) y.property
  let z : Fin n → boundedFamilies A A I :=
    fun j ↦ ⟨UniformFun.ofFun (fun i ↦ a i j), ha j⟩
  refine ⟨∑ j, z j ⊗ₜ[A] g j, Subtype.ext (UniformFun.toFun.injective (funext fun i ↦ ?_))⟩
  rw [familyTensor_eval]
  exact he i

end Tensor

/-- The algebraic tensor map is dense on all bounded families exactly for finite algebras. -/
theorem finite_iff_denseRange_familyTensor [IsUniform A] [IsUniform B] [CompleteSpace B] :
    Module.Finite A B ↔ ∀ I : Type v, DenseRange (familyTensor A B I) := by
  constructor
  · intro h I
    exact (familyTensor_surjective_of_finite A B I h).denseRange
  · intro h
    exact finite_of_familyDensity (familyDensity_of_denseRange A B _ (h _))

open TensorProduct in
/-- Any continuous extension of the tensor map along a dense map has the same density test.
This applies to the separated completed tensor product by its defining properties. -/
theorem finite_iff_denseRange_extension [IsUniform A] [IsUniform B] [CompleteSpace B]
    {D : Type v → Type w} [∀ I, TopologicalSpace (D I)]
    (ι : ∀ I : Type v, (boundedFamilies A A I ⊗[A] B) → D I)
    (μ : ∀ I : Type v, D I → boundedFamilies A B I)
    (hι : ∀ I, DenseRange (ι I)) (hμ : ∀ I, Continuous (μ I))
    (hcomm : ∀ I, μ I ∘ ι I = familyTensor A B I) :
    Module.Finite A B ↔ ∀ I : Type v, DenseRange (μ I) := by
  rw [finite_iff_denseRange_familyTensor]
  exact forall_congr' fun I ↦ by
    rw [← hcomm]
    exact ⟨DenseRange.of_comp, fun h ↦ h.comp (hι I) (hμ I)⟩

end LocalPerfectoid.ScottishBook
