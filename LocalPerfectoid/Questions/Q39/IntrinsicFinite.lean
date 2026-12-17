module

public import LocalPerfectoid.Questions.Q39.AdicFinite
public import LocalPerfectoid.Questions.Q39.Intrinsic
public import LocalPerfectoid.Questions.Q39.ModelIso
public import LocalPerfectoid.Questions.Q39.UnitTestIso

/-! # The finite denominator-one criterion on the abstract ring alone -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts

namespace Change
variable {B C α : Type} [CommRing B] [CommRing C] {k : ℕ}

theorem map_entries (σ : B →+* C) {f : α → B} {x : Cochains B α k}
    (hx : Entries f x) : Entries (σ ∘ f) (σ ∘ x) := by
  refine ⟨map_alternates σ hx.1, fun t ↦ ?_⟩
  have he := Ideal.mem_map_of_mem σ (hx.2 t)
  rw [Ideal.map_pow, ideal, Ideal.map_span, ← Set.range_comp] at he
  exact he

private theorem map_diff (σ : B →+* C) (f : α → B) (x : Cochains B α k) :
    σ ∘ differential f k x = differential (σ ∘ f) k (σ ∘ x) := by
  simpa only [pow_one] using map_differential σ f 1 x

/-- Transport finite arrays between isomorphic ring inclusions. -/
theorem UnitFiniteEquations.map {R : Subring B} {j : ℕ}
    (ht : UnitFiniteEquations R j) (e : B ≃+* C) :
    UnitFiniteEquations (R.map e.toRingHom) j := by
  let S := R.map e.toRingHom
  let u : R ≃+* S := R.equivMapOfInjective e.toRingHom e.injective
  have eq (a : S) : R.subtype (u.symm a) = e.symm (S.subtype a) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact congrArg S.subtype (u.apply_symm_apply a)
  obtain ⟨w, hw, H⟩ := ht
  refine ⟨u w, hw.map e.toRingHom, ?_⟩
  intro ι _ _ g hg T _ i x hx hd
  have ht' : ideal (R.subtype ∘ (u.symm.toRingHom ∘ g)) = ⊤ := by
    rw [show R.subtype ∘ (u.symm.toRingHom ∘ g) = e.symm.toRingHom ∘ (S.subtype ∘ g)
      from funext (fun a ↦ eq (g a))]
    exact map_ideal_top _ hg
  have hd' (a : T) : differential (u.symm.toRingHom ∘ g) _ (u.symm.toRingHom ∘ x a) = 0 := by
    rw [← map_diff, hd]
    funext t
    exact map_zero _
  obtain ⟨κ, hκ, hn, h, hh, he⟩ := H _ ht' i _ (fun a ↦ map_entries _ (hx a)) hd'
  refine ⟨κ, hκ, hn, u.toRingHom ∘ h, map_ideal_top e.toRingHom hh, fun a ↦ ?_⟩
  obtain ⟨y, hy, he'⟩ := he a
  have eg : u.toRingHom ∘ (u.symm.toRingHom ∘ g) = g := funext (fun _ ↦ u.apply_symm_apply _)
  refine ⟨u.toRingHom ∘ y, ?_, fun t ↦ ?_⟩
  · have hy' := map_entries u.toRingHom hy
    rwa [map_combine, eg] at hy'
  rw [← eg, ← map_combine, ← map_diff]
  rw [Function.comp_apply, he', map_mul, map_mul, map_prod]
  exact congrArg (fun v ↦ u w * ((∏ b, u (h (t b).2)) * v)) (u.apply_symm_apply _)

end Change

namespace Intrinsic
open TauCeti TauCeti.Huber
open scoped Integral

/-- The model, multiplier and array equations require only the abstract ring. -/
def FiniteCriterion (B : Type) [CommRing B] (j : ℕ) : Prop :=
  ∃ R : Subring B, Model R ∧ Change.UnitFiniteEquations R j

theorem finiteCriterion_congr {B C : Type} [CommRing B] [CommRing C] (e : B ≃+* C) (j : ℕ) :
    FiniteCriterion B j ↔ FiniteCriterion C j := by
  constructor
  · rintro ⟨R, hr, ht⟩
    exact ⟨_, hr.map e, ht.map e⟩
  rintro ⟨R, hr, ht⟩
  exact ⟨_, hr.map e.symm, ht.map e.symm⟩

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [IsHuberRing B] (hB : IsAffinoidAlgebra K B)

include hB in
theorem criterion_iff_finite (j : ℕ) : Criterion B j ↔ FiniteCriterion B j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := hB.isNoetherianRing
  obtain ⟨e, he, hp⟩ := Affinoid.exists_isolated_powerBounded B
  have hm := projected_model hB e he hp
  refine exists_congr fun R ↦ and_congr_right fun hr ↦ ?_
  rw [hr.unique hm]
  obtain ⟨π, hπ⟩ := Change.exists_pseudo (open_projected e he)
  exact (Change.unitFiniteEquations_iff (open_projected e he) hπ j).symm

theorem bounded_iff_finite (S : Pair B) (P : PairOfDefinition B)
    (hP : P.ringOfDefinition ≤ S.plus) (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : group hB S P hP (k.val + 1), u • z = 0) ↔ FiniteCriterion B j :=
  (bounded_iff hB S P hP j).trans (criterion_iff_finite hB j)

end Intrinsic
end ScottishThirtyNine.Charts
end
