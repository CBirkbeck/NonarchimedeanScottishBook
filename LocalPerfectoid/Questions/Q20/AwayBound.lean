module
public import LocalPerfectoid.Questions.Q20.CoordinatesAway

/-! # Bounded multipliers from a free principal open with invertible discriminant -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function TauCeti.Huber TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {R S C : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing C]
    [Algebra R C] [IsReduced R] [IsReduced S] [IsReduced C]
    [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

local notation "O" => powerBoundedSubring R
local notation "j" => algebraMap R S
local notation "D" => S ⊗[R] C
local notation "k" => (Algebra.TensorProduct.includeRight : C →ₐ[R] (D))

theorem away_bound [Algebra (O) S] [IsScalarTower (O) R S]
    {d : R} (hd : d ≠ 0) [IsLocalization.Away d S]
    (b : ι → C) (hb : Submodule.span R (Set.range b) = ⊤) (hb' : ∀ i, IsIntegral (O) (b i))
    (u : κ → ι) (e : Module.Basis κ S (D)) (he : ∀ i, e i = k (b (u i)))
    (h : IsUnit (Algebra.discr S e)) :
    ∃ s : R, s ≠ 0 ∧ ∃ I : Submodule (O) C, I.FG ∧
      ∀ x : C, IsIntegral (O) x → s • x ∈ I := by
  have : Nontrivial S := away_nontrivial hd
  obtain ⟨a,ha,hx⟩ := scaled_coordinates d b hb e
    (fun i ↦ (he i).symm ▸ (hb' _).map k) h
  obtain ⟨z,hz⟩ := lattice_multiple d
  let v : O := ⟨(z:R)*d,hz⟩
  have hv : d ∣ algebraMap (O) R v := dvd_mul_left _ _
  have hvu : IsUnit (j v.val) := by
    change IsUnit (j ((z:R)*d))
    rw [map_mul]
    exact (z.isUnit.map _).mul (IsLocalization.Away.algebraMap_isUnit d)
  have hne : v.val*a ≠ 0 := fun hzero ↦
    (hvu.mul ha).ne_zero (by rw [← map_mul,hzero,map_zero])
  refine ⟨v.val*a,hne,Submodule.span (O) (Set.range (b ∘ u)),
    Submodule.fg_span (Set.finite_range _),?_⟩
  intro x hxi
  choose y hy hy' using hx x hxi
  have h₀ := scaled_identity d e (b ∘ u) he x a y hy
  have hm (i : κ) : v.val * y i ∈ (O) := by
    obtain ⟨t,ht⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (A := R)
      (lift_integrality (hy' i) v hv)
    exact ht ▸ t.property
  apply (Submodule.mem_span_range_iff_exists_fun (O)).mpr
  refine ⟨fun i ↦ ⟨_,hm i⟩,?_⟩
  change ∑ i, (v.val * y i) • b (u i) = _
  have hl := congrArg (fun c ↦ (z:R) • c) h₀
  rw [← mul_smul,smul_zero,smul_sub,Finset.smul_sum,sub_eq_zero] at hl
  simp_rw [mul_smul (v.val)]
  exact hl.symm

end ScottishTwenty.Ordinary
end
