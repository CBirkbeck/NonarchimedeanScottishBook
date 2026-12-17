module
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Bijectivity of relative Frobenius on a tensor product -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti Function TensorProduct

variable {R T C : Type} [CommRing R] [CommRing T] [CommRing C]
    {p : ℕ} [hp : Fact p.Prime] {π : R} (hd : π ^ p ∣ (p : R))

private lemma inverse_root (hf : Bijective (frobeniusModPow p hd))
    (j : R →+* T) (hj : j π = 0) :
    ∃ f : R →+* T, ∀ x, f (x ^ p) = j x := by
  let e := RingEquiv.ofBijective (frobeniusModPow p hd) hf
  let k : R ⧸ Ideal.span {π} →+* T := Ideal.Quotient.lift _ j
    (fun x hx ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, hj, zero_mul])
  refine ⟨k.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _)), ?_⟩
  intro x
  change k (e.symm (Ideal.Quotient.mk _ (x ^ p))) = _
  rw [← frobeniusModPow_mk hd]
  exact congrArg k (e.symm_apply_apply _)

private lemma inverse_unique (hf : Surjective (frobeniusModPow p hd))
    {j k : R →+* T} (hj : j (π ^ p) = 0) (hk : k (π ^ p) = 0)
    (h : ∀ x, j (x ^ p) = k (x ^ p)) (y : R) : j y = k y := by
  obtain ⟨x, b, hb⟩ := (frobeniusModPow_surjective_iff hd).mp hf y
  rw [sub_eq_iff_eq_add.mp hb, map_add, map_add, map_mul, map_mul, hj, hk, h, zero_mul, zero_mul]

include hd in
private lemma frob_add (x y : R) (f : R →+* T) (h : f (π ^ p) = 0) :
    f ((x + y) ^ p) = f (x ^ p) + f (y ^ p) := by
  obtain ⟨a, ha⟩ := exists_add_pow_prime_eq hp.out x y
  obtain ⟨b, hb⟩ := hd
  rw [ha, hb]
  simp only [map_add, map_mul, h, zero_mul, add_zero]

variable [Algebra R T] [Algebra R C]
local notation "L" => T ⊗[R] C
local notation "w" => (algebraMap R (L) π)

private lemma tensorRingLift {Q : Type} [CommRing Q] (f : T →+* Q) (g : C →+* Q)
    (hfg : ∀ x, f (algebraMap R T x) = g (algebraMap R C x)) :
    ∃ u : (L) →+* Q, ∀ x y, u (x ⊗ₜ[R] y) = f x * g y := by
  let _ : Algebra R Q := (f.comp (algebraMap R T)).toAlgebra
  let f' : T →ₐ[R] Q := { f with commutes' := fun _ ↦ rfl }
  let g' : C →ₐ[R] Q := { g with commutes' := fun a ↦ (hfg a).symm }
  let u : (L) →+* Q := (Algebra.TensorProduct.lift f' g' (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hu (x : T) (y : C) : u (x ⊗ₜ y) = f x * g y :=
    Algebra.TensorProduct.lift_tmul f' g' _ x y
  exact ⟨u, hu⟩

/-- Relative Frobenius is an isomorphism already on the algebraic tensor
product. No flatness or separatedness assumptions enter this assertion. -/
theorem tensor_frob (hT : algebraMap R T π ^ p ∣ (p : T))
    (hC : algebraMap R C π ^ p ∣ (p : C)) (hL : (w) ^ p ∣ (p : L))
    (hf : Bijective (frobeniusModPow p hd))
    (hfT : Bijective (frobeniusModPow p hT))
    (hfC : Bijective (frobeniusModPow p hC)) :
    Bijective (frobeniusModPow p hL) := by
  let Q := (L) ⧸ Ideal.span {w}
  let j : (L) →+* Q := Ideal.Quotient.mk _
  let q := Ideal.Quotient.mk (Ideal.span {(w) ^ p})
  let i := (Algebra.TensorProduct.includeLeft : T →ₐ[R] (L))
  let k := (Algebra.TensorProduct.includeRight : C →ₐ[R] (L))
  have hw : j (w) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨f, he⟩ := inverse_root hT hfT (j.comp i.toRingHom)
    (by change j (i _) = _; rw [AlgHom.commutes, hw])
  obtain ⟨g, hg⟩ := inverse_root hC hfC (j.comp k.toRingHom)
    (by change j (k _) = _; rw [AlgHom.commutes, hw])
  have h₁ : f.comp (algebraMap R T) (π ^ p) = 0 := by
    rw [RingHom.comp_apply, map_pow, he]
    change j (i _) = _
    rw [AlgHom.commutes, hw]
  have h₂ : g.comp (algebraMap R C) (π ^ p) = 0 := by
    rw [RingHom.comp_apply, map_pow, hg]
    change j (k _) = _
    rw [AlgHom.commutes, hw]
  have hfg := inverse_unique hd hf.2 h₁ h₂ (fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, map_pow (algebraMap R T), map_pow (algebraMap R C),
      he, hg]
    change j (i _) = j (k _)
    rw [AlgHom.commutes, AlgHom.commutes])
  obtain ⟨u, hu⟩ := tensorRingLift f g hfg
  have hu₀ : u ((w) ^ p) = 0 := by
    have h := i.commutes π
    have h' : (w) ^ p = i (algebraMap R T (π ^ p)) := by rw [map_pow, map_pow, h]
    rw [h']
    change u ((algebraMap R T (π ^ p)) ⊗ₜ (1 : C)) = _
    rw [hu, map_one, mul_one]
    exact h₁
  constructor
  · apply (frobeniusModPow_injective_iff hL).mpr
    intro x hx
    have hux : u (x ^ p) = j x := by
      clear hx
      induction x with
      | add a b ha hb => rw [frob_add hL _ _ u hu₀, ha, hb, map_add]
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_pow, hu, he, hg]
        change j (i a) * j (k b) = _
        rw [← map_mul]
        simp only [i, k, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    obtain ⟨b, hb⟩ := hx
    change j x = _
    rw [← hux, hb, map_mul, hu₀, zero_mul]
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change ∃ z, frobeniusModPow p hL z = q x
    have hit {x : L} (hx : ∃ a, (w) ^ p ∣ x - a ^ p) :
        ∃ z, frobeniusModPow p hL z = q x := by
      obtain ⟨a, ha⟩ := hx
      exact ⟨j a, (frobeniusModPow_mk hL a).trans
        (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm⟩
    induction x with
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
    | tmul a b =>
      obtain ⟨x, hx⟩ := (frobeniusModPow_surjective_iff hT).mp hfT.2 a
      obtain ⟨y, hy⟩ := (frobeniusModPow_surjective_iff hC).mp hfC.2 b
      have ha := map_dvd i hx
      have hb := map_dvd k hy
      rw [map_pow, AlgHom.commutes, map_sub, map_pow] at ha hb
      obtain ⟨s, hs⟩ := hit ⟨_, ha⟩
      obtain ⟨t, ht⟩ := hit ⟨_, hb⟩
      refine ⟨s * t, ?_⟩
      rw [map_mul, hs, ht, ← map_mul]
      simp only [i, k, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end ScottishTwenty.Purity
end
