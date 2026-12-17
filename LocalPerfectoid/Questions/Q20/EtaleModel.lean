module
public import LocalPerfectoid.Questions.Q20.ProjectiveRoots
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import TauCeti.RingTheory.Perfectoid.Pair

/-! # Uniform completion of the generic fibre of a finite étale model -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

/-- Integral elements of a smooth base change along a relatively integrally closed
map already come from the smooth factor. -/
theorem integral_from_model {R C D : Type} [CommRing R] [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D] [IsIntegrallyClosedIn R D] [Algebra.Smooth R C]
    {x : C ⊗[R] D} (hx : IsIntegral R x) : ∃ c : C, c ⊗ₜ[R] (1 : D) = x := by
  let f := TensorProduct.toIntegralClosure R C D
  have h (z : C ⊗[R] integralClosure R D) : ∃ c : C, c ⊗ₜ[R] (1 : D) = (f z).val := by
    induction z with
    | tmul c y =>
      obtain ⟨s, hs⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
        (show IsIntegral R y.val from y.property)
      refine ⟨s • c, ?_⟩
      change (s • c) ⊗ₜ[R] (1 : D) =
        Algebra.TensorProduct.map (AlgHom.id R C) (integralClosure R D).val (c ⊗ₜ[R] y)
      rw [smul_tmul, Algebra.smul_def, mul_one, hs, Algebra.TensorProduct.map_tmul]
      rfl
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [add_tmul, ha, hb, map_add]; rfl⟩
  obtain ⟨u, hu⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := C) (B := D)).2 (⟨x, hx.tower_top (A := C)⟩ : integralClosure C (C ⊗[R] D))
  obtain ⟨c, hc⟩ := h u
  exact ⟨c, hc.trans (congrArg Subtype.val hu)⟩

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

/-- It suffices that the generic fibre admit a finite étale model over the
power-bounded elements. The integral closure and its Frobenius need not be specified. -/
theorem perfectoid_of_etale_model {C : Type} [CommRing C] [Algebra (S) C]
    [Module.Finite (S) C] [Algebra.Etale (S) C]
    (e : (C ⊗[↥(S)] A) ≃ₐ[↥(S)] B)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  let k : C →ₐ[↥(S)] B := e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let j : C →ₐ[↥(S)] (T) := k.codRestrict _ fun x ↦ (Algebra.IsIntegral.isIntegral x).map k
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨c, hc⟩ := integral_from_model
      ((show IsIntegral (S) x.val from x.property).map e.symm.toAlgHom)
    exact ⟨c, Subtype.ext ((congrArg e hc).trans (e.apply_symm_apply _))⟩
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
  apply completion_of_surjective B w hw v hv hd
  intro x
  obtain ⟨c, rfl⟩ := hj x
  obtain ⟨y, hy⟩ := lattice_roots («S» := ↥(S)) (p := p) c
  refine ⟨j y, dvd_trans (b := (p : T)) ?_ ?_⟩
  · simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S) (T)) hd
  · simpa only [map_sub, map_pow, map_natCast] using map_dvd j hy

end ScottishTwenty.Content
end
