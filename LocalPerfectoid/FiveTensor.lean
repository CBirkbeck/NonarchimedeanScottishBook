module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
namespace ScottishFive

open scoped TensorProduct
open AdicCompletion
noncomputable section

/-! # Computing the completed tensor product over the p-adic integers

Modulo each power of p, maps out of the completed factor are determined on
the original ring. The two scalar maps from the p-adic integers agree
automatically in any target annihilated by a power of p.
-/

abbrev padicIdeal (p : ℕ) (A : Type) [CommRing A] : Ideal A := Ideal.span {(p : A)}
abbrev Hat (p : ℕ) (A : Type) [CommRing A] := AdicCompletion (padicIdeal p A) A

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] {p n : ℕ}

private theorem nil_quot (p : ℕ) (A : Type) [CommRing A] (n : ℕ) :
    (p : A ⧸ (padicIdeal p A)^n)^n = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _),← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _

private theorem nil_map (ht : (p : T)^n = 0) (f : A →+* T) :
    ∀ a ∈ (padicIdeal p A)^n, f a = 0 := by
  intro a ha
  rw [padicIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
  obtain ⟨x,rfl⟩ := ha
  rw [map_mul,map_pow,map_natCast,ht,zero_mul]

private theorem extend_hat (ht : (p : T)^n = 0) (f : A →+* T) :
    ∃ g : Hat p A →+* T, ∀ a, g (algebraMap A (Hat p A) a) = f a := by
  refine ⟨(Ideal.Quotient.lift _ f (nil_map ht f)).comp (evalₐ _ n).toRingHom,fun a => ?_⟩
  change Ideal.Quotient.lift _ f (nil_map ht f) (evalₐ (padicIdeal p A) n (of _ A a)) = _
  rw [evalₐ_of,Ideal.Quotient.lift_mk]

private theorem unique_hat (ht : (p : T)^n = 0) (f g : Hat p A →+* T)
    (h : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a)) : f = g := by
  apply RingHom.ext
  intro x
  let I := padicIdeal p A
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (eval I A n x)
  have hzero : x - of I A a ∈ (eval I A n).ker := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    rw [eval_of]
    exact ha.symm
  have hfg : I.FG := Submodule.fg_span_singleton _
  rw [← pow_smul_top_eq_ker_eval hfg, show I ^ n = Ideal.span {(p:A)^n} from Ideal.span_singleton_pow _ _,
    Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hzero
  obtain ⟨y,_,hy⟩ := hzero
  rw [Algebra.smul_def,map_pow,map_natCast] at hy
  rw [← sub_add_cancel x (of I A a),← hy,map_add,map_add,map_mul,map_mul,map_pow,map_pow,
    map_natCast,map_natCast,ht]
  exact congrArg (fun t => 0 * f y + t) (h a) |>.trans (by rw [zero_mul,zero_mul];rfl)

private theorem scalar_unique [Fact p.Prime] (ht : (p : T)^n = 0)
    (f g : ℤ_[p] →+* T) (x : ℤ_[p]) : f x = g x := by
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
  rw [← sub_add_cancel x (x.appr n),hy]
  simp only [map_add,map_mul,map_pow,map_natCast,ht,zero_mul]

private theorem comparison (φ : A →+* B)
    (hext : ∀ (n : ℕ) (T : Type) [CommRing T], (p : T)^n = 0 → ∀ (f : A →+* T),
      ∃! g : B →+* T, g.comp φ = f) :
    Nonempty (Hat p A ≃+* Hat p B) := by
  let I := padicIdeal p A
  let J := padicIdeal p B
  have hφ : I ≤ J.comap φ := by
    apply Ideal.span_le.mpr
    rintro a (rfl : a = (p:A))
    exact Ideal.mem_comap.mpr (by rw [map_natCast]; exact Ideal.mem_span_singleton_self _)
  refine ⟨(mapEquivOfBijective (I := I) (I' := J) φ.toIntAlgHom hφ ?_).toRingEquiv⟩
  intro n
  let f := Ideal.Quotient.mk (I^n)
  let g := Ideal.Quotient.mk (J^n)
  let e := Ideal.quotientMap (J^n) φ
    ((Ideal.pow_right_mono hφ n).trans (Ideal.le_comap_pow _ n))
  obtain ⟨r,hr,-⟩ := hext n _ (nil_quot p A n) f
  let l := Ideal.Quotient.lift _ r (nil_map (nil_quot p A n) r)
  have hr' : e.comp r = g := by
    apply (hext n _ (nil_quot p B n) (g.comp φ)).unique _ rfl
    rw [RingHom.comp_assoc,hr]
    exact RingHom.ext fun _ => rfl
  have h1 : Function.LeftInverse l e := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun hr a
  have h2 : Function.RightInverse l e := by
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun hr' b
  exact ⟨h1.injective,h2.surjective⟩

open Algebra.TensorProduct

variable (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W] [Algebra ℤ_[p] W]
  {H C : Type} [CommRing H] [CommRing C] [Algebra ℤ_[p] C]

private theorem make_extension {n : ℕ} (ht : (p : T)^n = 0) (e : Hat p H ≃+* C)
    (f : W ⊗[ℤ] H →+* T) :
    ∃ g : W ⊗[ℤ_[p]] C →+* T,
      (∀ w, g (w ⊗ₜ[ℤ_[p]] 1) = f (w ⊗ₜ[ℤ] 1)) ∧
      ∀ h, g (1 ⊗ₜ[ℤ_[p]] e (algebraMap H _ h)) = f (1 ⊗ₜ[ℤ] h) := by
  let l := f.comp includeLeftRingHom
  obtain ⟨r,hr⟩ := extend_hat ht (f.comp includeRight.toRingHom)
  let _ := (l.comp (algebraMap ℤ_[p] W)).toAlgebra
  let L : W →ₐ[ℤ_[p]] T := { l with commutes' := fun _ => rfl }
  let R : C →ₐ[ℤ_[p]] T :=
    { r.comp e.symm.toRingHom with
      commutes' := scalar_unique ht ((r.comp e.symm.toRingHom).comp (algebraMap ℤ_[p] C))
        (algebraMap ℤ_[p] T) }
  refine ⟨(lift L R (fun _ _ => Commute.all _ _)).toRingHom,?_,?_⟩
  · intro w
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,lift_tmul,map_one,mul_one]
    rfl
  · intro h
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,lift_tmul,map_one,one_mul]
    change r (e.symm (e _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact hr h

/-- The integral p-adic tensor does not change if the second factor is
completed and the scalars are extended to the p-adic integers. -/
theorem completed_tensor_equiv (e : Hat p H ≃+* C) :
    Nonempty (Hat p (W ⊗[ℤ] H) ≃+* Hat p (W ⊗[ℤ_[p]] C)) := by
  let φ : W ⊗[ℤ] H →+* W ⊗[ℤ_[p]] C :=
    (Algebra.TensorProduct.lift (R := ℤ) (S := ℤ) (A := W) (B := H) (C := W ⊗[ℤ_[p]] C)
      (includeLeftRingHom (A := W) (B := C) (R := ℤ_[p])).toIntAlgHom
      ((includeRight (A := W) (B := C) (R := ℤ_[p])).toRingHom.comp
        (e.toRingHom.comp (algebraMap H _))).toIntAlgHom (fun _ _ => Commute.all _ _)).toRingHom
  have hl (w : W) : φ (w ⊗ₜ[ℤ] 1) = w ⊗ₜ[ℤ_[p]] 1 := by
    unfold φ
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,lift_tmul,map_one,mul_one]
    rfl
  have hr (h : H) : φ (1 ⊗ₜ[ℤ] h) = 1 ⊗ₜ[ℤ_[p]] e (algebraMap H _ h) := by
    unfold φ
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,lift_tmul,map_one,one_mul]
    rfl
  apply comparison φ
  intro n T _ ht f
  obtain ⟨g,hg,hh⟩ := make_extension p W ht e f
  refine ⟨g,?_,?_⟩
  · apply Algebra.TensorProduct.ringHom_ext
    · exact RingHom.ext fun w => (congrArg g (hl w)).trans (hg w)
    · exact RingHom.ext fun h => (congrArg g (hr h)).trans (hh h)
  · intro g' h'
    apply Algebra.TensorProduct.ringHom_ext
    · apply RingHom.ext
      intro w
      exact ((congrArg g' (hl w)).symm.trans (RingHom.congr_fun h' (w ⊗ₜ[ℤ] 1))).trans
        (hg w).symm
    · let i := (includeRight (R := ℤ_[p]) (A := W) (B := C)).toRingHom
      have hu : (g'.comp i).comp e.toRingHom = (g.comp i).comp e.toRingHom :=
        unique_hat ht _ _ (fun h =>
          ((congrArg g' (hr h)).symm.trans (RingHom.congr_fun h' (1 ⊗ₜ[ℤ] h))).trans (hh h).symm)
      apply RingHom.ext
      intro c
      obtain ⟨z,rfl⟩ := e.surjective c
      exact RingHom.congr_fun hu z

end
end ScottishFive
