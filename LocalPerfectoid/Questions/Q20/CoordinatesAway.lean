module
public import LocalPerfectoid.Questions.Q20.ClearIntegral
public import LocalPerfectoid.Questions.Q20.IntegralCoordinates

/-! # Effective multipliers on a principal open -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Polynomial TauCeti.Huber TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

variable {R S C : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing C]
    [Algebra R C] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

local notation "j" => algebraMap R S
local notation "D" => S ⊗[R] C
local notation "k" => (Algebra.TensorProduct.includeRight : C →ₐ[R] (D))

omit [DecidableEq κ] in
theorem lift_coordinates (b : ι → C) (hb : Submodule.span R (Set.range b) = ⊤)
    (e : Module.Basis κ S (D)) {a : R}
    (ha : ∀ (l : ι) (i : κ), ∃ y : R, j a * e.equivFun (k (b l)) i = j y)
    (x : C) (i : κ) : ∃ y : R, j a * e.equivFun (k x) i = j y := by
  obtain ⟨r,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show x ∈ Submodule.span R (Set.range b) from hb.symm ▸ Submodule.mem_top)
  choose v hv using fun l ↦ ha l i
  refine ⟨∑ l, r l * v l,?_⟩
  rw [map_sum,map_sum,map_sum,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,← IsScalarTower.algebraMap_smul S (r l),map_smul,Pi.smul_apply,smul_eq_mul,
    mul_left_comm,hv,map_mul]

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
local notation "O" => powerBoundedSubring R

theorem scaled_coordinates [Algebra (O) S] [IsScalarTower (O) R S]
    [IsReduced S] (d : R) [IsLocalization.Away d S]
    (b : ι → C) (hb : Submodule.span R (Set.range b) = ⊤)
    (e : Module.Basis κ S (D)) (he : ∀ i, IsIntegral (O) (e i))
    (h : IsUnit (Algebra.discr S e)) :
    ∃ a : R, IsUnit (j a) ∧ ∀ x : C, IsIntegral (O) x →
      ∀ i, ∃ y : R, j a * e.equivFun (k x) i = j y ∧ IsIntegral (O) (j y) := by
  let N := (Algebra.traceMatrix S e)⁻¹
  let v : (ι × κ) ⊕ (κ × κ) → S := Sum.elim
    (fun t ↦ e.equivFun (k (b t.1)) t.2) (fun t ↦ N t.1 t.2)
  obtain ⟨a,ha,he'⟩ := clear_list d v
  have hv (i l : κ) : IsIntegral (O) (j a.val * N i l) := by
    obtain ⟨y,hy⟩ := he' (.inr (i,l))
    change j a.val * N i l = j y.val at hy
    rw [hy]
    exact IsIntegral.algebraMap (isIntegral_algebraMap (x := y))
  have ht (l : ι) (i : κ) : ∃ y : R, j a.val * e.equivFun (k (b l)) i = j y := by
    obtain ⟨y,hy⟩ := he' (.inl (l,i))
    exact ⟨_,hy⟩
  refine ⟨a.val,ha,fun x hx i ↦ ?_⟩
  obtain ⟨y,hy⟩ := lift_coordinates b hb e ht x i
  exact ⟨y,hy,hy ▸ integral_coordinates e h he hv (hx.map k) i⟩

omit [DecidableEq κ] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] in
theorem scaled_identity [IsReduced C] (d : R) [IsLocalization.Away d S]
    (e : Module.Basis κ S (D)) (v : κ → C) (hv : ∀ i, e i = k (v i))
    (x : C) (a : R) (y : κ → R)
    (hy : ∀ i, j a * e.equivFun (k x) i = j (y i)) :
    d • (a • x - ∑ i, y i • v i) = 0 := by
  have hk : k (a • x - ∑ i, y i • v i) = 0 := by
    rw [map_sub,sub_eq_zero,map_sum,map_smul,← IsScalarTower.algebraMap_smul S a]
    conv_lhs => rw [← e.sum_equivFun (k x),Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,hy,hv,map_smul,← IsScalarTower.algebraMap_smul S (y i)]
  let _ : Algebra C (D) := Algebra.TensorProduct.rightAlgebra
  rw [Algebra.smul_def]
  exact kill_away (d := algebraMap R C d) (S := D) hk

end ScottishTwenty.Ordinary
end
