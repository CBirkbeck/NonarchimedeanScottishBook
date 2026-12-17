module
public import LocalPerfectoid.Questions.Q20.CriticalModel

/-! # A finite étale model without any condition on the critical values -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

namespace Data
variable (D : Data S ι)

lemma injective {I : Ideal R} (hI : I ^ 2 = ⊥) {f g : D.Model →ₐ[S] R}
    (h : (Ideal.Quotient.mkₐ S I).comp f = (Ideal.Quotient.mkₐ S I).comp g) : f = g := by
  have hm (z) : f z - g z ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun h z)
  let v := fun i ↦ f (D.y i) - g (D.y i)
  obtain ⟨hx, hy⟩ := D.only hI (g D.x) (fun i ↦ g (D.y i)) (D.solution_hom g) (hm D.x)
    (v := v) (fun i ↦ hm (D.y i)) (by
      simpa only [Pi.add_def, v, add_sub_cancel] using D.solution_hom f)
  exact D.ext (sub_eq_zero.mp hx) (fun i ↦ sub_eq_zero.mp (congrFun hy i))

lemma surjective {I : Ideal R} (hI : I ^ 2 = ⊥) (f : D.Model →ₐ[S] (R ⧸ I)) :
    ∃ g : D.Model →ₐ[S] R, (Ideal.Quotient.mkₐ S I).comp g = f := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f D.x)
  choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (f (D.y i))
  let r := Ideal.Quotient.mkₐ S I
  have hx' : r x = f D.x := hx
  have hy' : ∀ i, r (y i) = f (D.y i) := hy
  have hf : aeval x D.F ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r _ = _
    rw [← aeval_algHom_apply, hx']
    exact (D.solution_hom f).1
  have he (i) : D.e x y i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r _ = _
    rw [e, b, map_sub, map_mul, map_sub, hx', hy', AlgHom.commutes, AlgHom.commutes]
    exact (D.solution_hom f).2.1 i
  have hh (i) : D.h x y i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r _ = _
    rw [h, map_sub, map_pow, ← aeval_algHom_apply, hx', hy']
    exact (D.solution_hom f).2.2 i
  obtain ⟨u, hu, v, hv, h⟩ := D.correct hI x y hf he hh
  · refine ⟨D.lift _ _ h, D.ext ?_ (fun i ↦ ?_)⟩
    · change r (D.lift _ _ h D.x) = _
      rw [lift_x, map_add, hx', show r u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu, add_zero]
    · change r (D.lift _ _ h (D.y i)) = _
      rw [lift_y, Pi.add_apply, map_add, hy', show r (v i) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (hv i), add_zero]

instance etale : Algebra.Etale S D.Model where
  formallyEtale := Algebra.FormallyEtale.iff_comp_bijective.mpr
    fun _ _ _ _ hI ↦ ⟨fun _ _ ↦ D.injective hI, D.surjective hI⟩

theorem integral_x : IsIntegral S D.x := ⟨D.F, D.monic, D.exists_xy.1⟩

theorem integral_y (i : ι) : IsIntegral S (D.y i) := by
  apply IsIntegral.of_pow (n := D.m i) (Nat.succ_pos _)
  rw [sub_eq_zero.mp (D.exists_xy.2.2 i)]
  let a : integralClosure S D.Model := ⟨D.x, D.integral_x⟩
  have h : IsIntegral S ((integralClosure S D.Model).val (aeval a (D.U i))) :=
    (aeval a (D.U i)).property
  rw [← aeval_algHom_apply] at h
  exact h

instance finite : Module.Finite S D.Model := by
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction f using MvPolynomial.induction_on with
  | C s => exact isIntegral_algebraMap (x := s)
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul]
    apply hf.mul
    cases i with
    | none => exact D.integral_x
    | some j => exact D.integral_y j

end Data
end ScottishTwenty.Critical
end
