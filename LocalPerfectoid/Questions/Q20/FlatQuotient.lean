module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Faithful flatness of an algebra cut out by one universally regular equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TensorProduct Function

variable {D C T : Type} [CommRing D] [CommRing C] [CommRing T] [Algebra D C] [Algebra D T]
    (r : C) (f : C →ₐ[D] T) (hs : Surjective f) (hk : RingHom.ker f.toRingHom = Ideal.span {r})
    (hr : ∀ (E : Type) [CommRing E] [Algebra D E], IsRegular ((1 : E) ⊗ₜ[D] r))
    (hu : ∀ (E : Type) [CommRing E] [Algebra D E] [Nontrivial E], ¬IsUnit ((1 : E) ⊗ₜ[D] r))

private def times (C : Type) [CommRing C] [Algebra D C] (I : Ideal D) : I ⊗[D] C →ₗ[D] C :=
  (TensorProduct.lid D C).toLinearMap.comp (I.subtype.rTensor C)

private lemma times_tmul (I : Ideal D) (x : I) (c : C) :
    times C I (x ⊗ₜ[D] c) = (x : D) • c := rfl

private lemma times_map {I : Ideal D} (x : I ⊗[D] C) :
    f (times C I x) = times T I (f.toLinearMap.lTensor I x) := by
  induction x with
  | tmul x c => rw [times_tmul, map_smul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma times_range (I : Ideal D) (c : C) :
    c ∈ LinearMap.range (times C I) ↔ ((1 : D ⧸ I) ⊗ₜ[D] c) = 0 := by
  let h := Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I
  change _ ↔ h (Ideal.Quotient.mk _ c) = 0
  rw [map_eq_zero_iff h h.injective, Ideal.Quotient.eq_zero_iff_mem]
  unfold times
  rw [Ideal.subtype_rTensor_range, Ideal.smul_top_eq_map]
  rfl

include hr in
private lemma times_dvd (I : Ideal D) (y : C) (h : r * y ∈ LinearMap.range (times C I)) :
    y ∈ LinearMap.range (times C I) := by
  rw [times_range] at h ⊢
  apply (hr (D ⧸ I)).left
  dsimp only
  rw [mul_zero, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h]

include hs hk hr in
theorem flat_of_regular [Module.Flat D C] : Module.Flat D T := by
  apply Module.Flat.iff_rTensor_injective'.mpr
  intro I
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective I (show Surjective f.toLinearMap from hs) z
  have hk' : times C I x ∈ Ideal.span {r} := by
    rw [← hk, RingHom.mem_ker]
    change f (times C I x) = 0
    rw [times_map]
    unfold times
    rw [LinearMap.comp_apply, hz, map_zero]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hk'
  obtain ⟨w, hw⟩ := times_dvd r hr I y ⟨x, hy⟩
  let m := (LinearMap.mulLeft D r).lTensor I
  have hm (v : I ⊗[D] C) : times C I (m v) = r * times C I v := by
    induction v with
    | tmul a b =>
      change (a : D) • (r * b) = r * ((a : D) • b)
      rw [mul_smul_comm]
    | add a b ha hb => rw [map_add, map_add, map_add, mul_add, ha, hb]
  have he : x = m w := by
    apply (TensorProduct.lid D C).injective.comp (Module.Flat.rTensor_preserves_injective_linearMap
      I.subtype Subtype.val_injective)
    change times C I x = times C I (m w)
    rw [hm, hw, hy]
  rw [he]
  have hfr : f r = 0 := RingHom.mem_ker.mp (show r ∈ RingHom.ker f.toRingHom by
    rw [hk]; exact Ideal.subset_span (Set.mem_singleton _))
  clear he hw
  induction w with
  | tmul a b =>
    change a ⊗ₜ[D] (f (r * b)) = 0
    rw [map_mul, hfr, zero_mul, tmul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

include hs hk hu in
lemma nontrivial_fibre (E : Type) [CommRing E] [Algebra D E] [Nontrivial E] :
    Nontrivial (E ⊗[D] T) := by
  apply nontrivial_of_ne (1 : E ⊗[D] T) 0
  intro h
  have h1 : 1 ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id D E) f :
      E ⊗[D] C →+* E ⊗[D] T) := by rw [RingHom.mem_ker, map_one]; exact h
  change RingHom.ker (f : C →+* T) = _ at hk
  rw [Algebra.TensorProduct.lTensor_ker f hs, hk, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at h1
  exact hu E (isUnit_of_dvd_unit h1 isUnit_one)

include hs hk hr hu in
/-- A universally regular principal equation with nonempty fibres in a flat
algebra cuts out a faithfully flat algebra. -/
theorem flat_quotient [Module.Flat D C] : Module.FaithfullyFlat D T := by
  rw [Module.faithfullyFlat_iff]
  refine ⟨flat_of_regular r f hs hk hr, ?_⟩
  intro I hI h
  have := nontrivial_fibre r f hs hk hu (D ⧸ I)
  have h1 : (1 : T) ∈ LinearMap.range (times T I) := by
    unfold times
    rw [Ideal.subtype_rTensor_range, h]
    trivial
  exact one_ne_zero ((times_range I (1 : T)).mp h1 : (1 : (D ⧸ I) ⊗[D] T) = 0)

end ScottishTwenty.Purity
end
