module
public import LocalPerfectoid.Questions.Q09.PerfectAscent

/-! # Finite étale ascent over a continuous module retract of a perfect ring -/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti.Huber TensorProduct LocalPerfectoid.ScottishBook

private theorem sum_cont {D M N : Type*} [CommRing D] [AddCommGroup M] [AddCommGroup N]
    [Module D M] [Module.Finite D M] [TopologicalSpace D] [IsTopologicalRing D]
    [TopologicalSpace M] [IsModuleTopology D M] [TopologicalSpace N] [ContinuousAdd N]
    (r : M →+ N) (h : ∀ x : M, Continuous (fun d : D ↦ r (d • x))) : Continuous r := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin' D M
  rw [(IsModuleTopology.isQuotientMap_of_surjective hv).continuous_iff]
  have he (x : Fin n → D) : x = ∑ i, x i • Pi.single i 1 := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  exact (continuous_finsetSum Finset.univ (fun i _ ↦
    (h (v (Pi.single i 1))).comp (continuous_apply i))).congr fun x ↦ by
      change _ = r (v x)
      conv_rhs => rw [he x]
      simp only [map_sum,map_smul,Function.comp_apply]

variable (A B D : Type*) [CommRing A] [CommRing B] [CommRing D]
  [TopologicalSpace A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
  [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
  [CompleteSpace D] [T2Space D] [Algebra A B] [Algebra A D]
  [IsModuleTopology A B] [Module.Finite A B] [Algebra.Etale A B]

set_option maxHeartbeats 1600000 in
/-- No finiteness, flatness or étaleness of D over A is needed. In
particular, B need not become a product of copies of D. -/
theorem problem9_perfect_retract (p : ℕ) [Fact p.Prime] [CharP D p] [PerfectRing D p]
    (hd : Continuous (algebraMap A D)) (l : D →ₗ[A] A) (hc : Continuous l)
    (hl : l 1 = 1) : IsStablyUniform B := by
  let M := D ⊗[A] B
  let : TopologicalSpace M := moduleTopology D M
  have : IsModuleTopology D M := ⟨rfl⟩
  have : Module.Finite D M := by unfold M; infer_instance
  have : Algebra.Etale D M := by unfold M; infer_instance
  have : IsTopologicalRing M := IsModuleTopology.isTopologicalRing D M
  let : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have : IsTateRing M := IsTateRing.of_isModuleTopology (A := D)
  have : Module.FinitePresentation D M :=
    Module.FinitePresentation.of_finite_of_finitePresentation D M
  have : Module.Projective D M := Module.Flat.projective_of_finitePresentation
  obtain ⟨hm,ht⟩ := (isNaturallyComplete_iff (A := D) (M := M)).mp
    IsNaturallyComplete.of_projective
  have := perfect_etale D M p
  have : IsStablyUniform M := isStablyUniform_of_perfectRing (p := p) (by
    rw [← map_natCast (algebraMap D M),CharP.cast_eq_zero,map_zero])
  let e : B →ₐ[A] M := Algebra.TensorProduct.includeRight
  let w : B ⊗[A] D →ₗ[B] B := ((Algebra.linearMap A B).comp l).liftBaseChange B
  let r : M →ₗ[A] B := (w.restrictScalars A).comp (TensorProduct.comm A D B).toLinearMap
  have eq (d : D) (b : B) : r (d ⊗ₜ[A] b) = b * algebraMap A B (l d) := by
    change w ((TensorProduct.comm A D B) (d ⊗ₜ[A] b)) = _
    rw [TensorProduct.comm_tmul]
    simp [w]
  have h₁ : r 1 = 1 := by
    change r ((1:D) ⊗ₜ[A] (1:B)) = 1
    rw [eq,hl,map_one,one_mul]
  have hlin (b : B) (x : M) : r (e b * x) = b * r x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
    | tmul d a =>
      change r (((1:D) ⊗ₜ[A] b) * (d ⊗ₜ[A] a)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,eq,eq,mul_assoc]
  have he : Continuous e.toRingHom := by
    apply IsModuleTopology.continuous_of_ringHom (R := A)
    have : ContinuousSMul D M := IsModuleTopology.toContinuousSMul D M
    exact ((continuous_algebraMap D M).comp hd).congr (fun a ↦ by
      change algebraMap D M (algebraMap A D a) = e (algebraMap A B a)
      rw [e.commutes,IsScalarTower.algebraMap_apply A D M])
  refine Summand.stablyUniform _ r.toAddMonoidHom h₁ hlin he ?_
  apply sum_cont (D := D)
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [smul_add,map_add]
    exact hx.add hy
  | tmul d b =>
    have : ContinuousSMul A B := IsModuleTopology.toContinuousSMul A B
    refine ((continuous_const (y := b)).mul ((continuous_algebraMap A B).comp
      (hc.comp (continuous_id.mul (continuous_const (y := d)))))).congr ?_
    intro t
    change b * algebraMap A B (l (t*d)) = r (t • (d ⊗ₜ[A] b))
    rw [smul_tmul',eq,smul_eq_mul]

end ScottishNine
end
