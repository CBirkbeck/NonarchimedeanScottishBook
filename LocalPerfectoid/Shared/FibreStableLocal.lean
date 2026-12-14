module

public import LocalPerfectoid.Shared.FibreStableOrigin
public import LocalPerfectoid.Shared.FibreStableTop
import Mathlib.Tactic.Ring

/-!
# Applying conductor descent to rational localisations
-/

@[expose] public section
namespace LocalPerfectoid.Fibres.Control
noncomputable section

open TauCeti.Huber TauCeti.Localization Topology

variable {A D S R : Type*} [CommRing A] [CommRing D] [CommRing S] [CommRing R]

theorem inverse_mod_conductor (t s u : A) (hu : 1-s*u ∈ vanishes t) (n : ℕ) :
    ∃ v y : A, 1 = s^n*v + t*y := by
  have h : 1 - s^n * u^n ∈ vanishes t := by
    rw [← mul_pow]
    have h' := sub_dvd_pow_sub_pow 1 (s*u) n
    rw [one_pow] at h'
    obtain ⟨k,hk⟩ := h'
    rw [hk]
    exact (vanishes _).mul_mem_right _ hu
  obtain ⟨m,y,hy⟩ := mem_vanishes.mp h
  have h' := sub_dvd_pow_sub_pow 1 (1 - s^n * u^n) m
  rw [one_pow, sub_sub_cancel,hy] at h'
  obtain ⟨v,hv⟩ := h'
  exact ⟨u^n*v,y,by rw [← mul_assoc, ← hv, sub_add_cancel]⟩

variable [Algebra A S] [Algebra D R]
  (e : A →+* D) (s : A) [IsLocalization.Away s S] [IsLocalization.Away (e s) R]
  (j : S →+* R) (hj : ∀ a : A, j (algebraMap A S a) = algebraMap D R (e a))

include hj in
theorem map_fraction (a : A) : j (divBy a s) = divBy (e a) (e s) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := R) (e s)).mul_right_cancel
  rw [divBy_mul_algebraMap, ← hj,← map_mul,divBy_mul_algebraMap,hj]

include hj in
theorem reflect_coeff [IsDomain D] (he : Function.Injective e) (hs : s ≠ 0)
    (t u : A) (hu : 1-s*u ∈ vanishes t) (hcond : ∀ a : D, e t * a ∈ e.range)
    (x : S) (b : D) (hb : algebraMap D R b = j x) :
    ∃ a : A, e a = b ∧ algebraMap A S a = x := by
  have h0 : e s ≠ 0 := fun h => hs (he (h.trans (map_zero _).symm))
  have hi := IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj s x
  have h : b * e s ^ n = e c := by
    apply hi
    rw [map_mul,map_pow,hb, ← hj, ← map_pow, ← map_mul,hc,hj]
  obtain ⟨v,y,hv⟩ := inverse_mod_conductor t s u hu n
  obtain ⟨a,ha⟩ := hcond (b * e y)
  have heq : e (c*v+a) = b := by
    have h1 := congrArg e hv
    rw [map_one,map_add,map_mul,map_mul,map_pow] at h1
    rw [map_add,map_mul,ha,← h]
    calc
      _ = b * (e s ^ n * e v + e t * e y) := by ring
      _ = _ := by rw [← h1,mul_one]
  refine ⟨_,heq,?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow n).mul_right_cancel
  rw [hc, ← map_pow, ← map_mul, he (show e ((c*v+a)*s^n) = e c by
    rw [map_mul,map_pow,heq,h])]

theorem split_fraction (t u : A) (hu : 1-s*u ∈ vanishes t) (x : S) :
    ∃ a : A, ∃ y : S, x = algebraMap A S a + algebraMap A S t * y := by
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj s x
  obtain ⟨v,y,hv⟩ := inverse_mod_conductor t s u hu n
  refine ⟨c*v,x * algebraMap A S y,?_⟩
  have h := congrArg (algebraMap A S) hv
  rw [map_one,map_add,map_mul,map_mul,map_pow] at h
  rw [map_mul,← hc]
  calc
    x = x * (algebraMap A S s ^ n * algebraMap A S v +
      algebraMap A S t * algebraMap A S y) := by rw [← h,mul_one]
    _ = _ := by ring

theorem fraction_nilpotent (t f a : A) (h : f-s*a ∈ vanishes t) :
    ∃ n : ℕ, algebraMap A S t ∣ (divBy f s - algebraMap A S a)^n := by
  obtain ⟨m,y,hy⟩ := mem_vanishes.mp h
  have hs := (IsLocalization.Away.algebraMap_isUnit (S := S) s).pow m
  obtain ⟨z,hz⟩ := hs.dvd (a := algebraMap A S y)
  refine ⟨m,z,hs.mul_right_cancel ?_⟩
  rw [← mul_pow,sub_mul,divBy_mul_algebraMap,← map_mul,mul_comm a,← map_sub,← map_pow,
    hy,map_mul,hz]
  ring

variable [TopologicalSpace A] [IsTopologicalRing A]
  [TopologicalSpace D] [IsTopologicalRing D]

omit [IsTopologicalRing A] [IsTopologicalRing D] in
include hj in
theorem local_bound [IsDomain D] (he : Function.Injective e) (hs : s ≠ 0)
    (P : PairOfDefinition A) (Q : PairOfDefinition D)
    (L : Finset A) (M : Finset D) (hM : (M : Set D) = e '' (L : Set A))
    (hr : ∀ a, e a ∈ Q.ringOfDefinition ↔ a ∈ P.ringOfDefinition)
    (t u : A) (ht : t ∈ P.ringOfDefinition) (hu : 1-s*u ∈ vanishes t)
    (hcond : ∀ b : D, e t * b ∈ e.range)
    (hcond' : ∀ b ∈ Q.ringOfDefinition, e t * b ∈ Q.ringOfDefinition)
    (hh : ∀ f ∈ L, ∃ a ∈ P.ringOfDefinition, f-s*a ∈ vanishes t)
    (w : A) (hw : w ∈ P.ringOfDefinition)
    (hA : ∀ a : A, ∃ n : ℕ, w^n*a ∈ P.ringOfDefinition)
    (hR : ∀ z : R, ∃ n : ℕ, j (algebraMap A S w)^n*z ∈ Q.locSubring M (e s) R) :
    ∃ n : ℕ, ∀ x : S, j x ∈ Q.locSubring M (e s) R →
      algebraMap A S w ^ n * x ∈ P.locSubring L s S := by
  let U := Q.ringOfDefinition.map (algebraMap D R)
  let V := Q.locSubring M (e s) R
  let W := P.locSubring L s S
  let X := Set.range (fun f : (L : Set A) => (divBy (f : A) s : S))
  have hU : U ≤ V := by
    rintro _ ⟨b,hb,rfl⟩
    exact Q.algebraMap_mem_locSubring _ _ _ hb
  have hAU (a : A) (ha : a ∈ P.ringOfDefinition) : j (algebraMap A S a) ∈ U :=
    ⟨e a,(hr a).mpr ha,(hj a).symm⟩
  have hX : X ⊆ W := by
    rintro _ ⟨⟨f,hf⟩,rfl⟩
    exact P.divBy_mem_locSubring _ _ _ hf
  have hXV : ∀ f ∈ L, j (divBy f s) ∈ V := by
    intro f hf
    rw [map_fraction e s j hj]
    exact Q.divBy_mem_locSubring _ _ _ (show e f ∈ (M : Set D) by rw [hM]; exact ⟨f,hf,rfl⟩)
  have hW : W ≤ V.comap j := by
    dsimp [W]
    rw [P.locSubring_def]
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a,ha,rfl⟩|⟨⟨f,hf⟩,rfl⟩)
    · exact hU (hAU _ ha)
    · exact hXV _ hf
  have hV : V ≤ Subring.closure ((U : Set R) ∪ j '' X) := by
    dsimp [V]
    rw [Q.locSubring_def]
    refine Subring.closure_le.mpr ?_
    rintro _ (h|⟨⟨b,hb⟩,rfl⟩)
    · exact Subring.subset_closure (.inl h)
    · rw [hM] at hb
      obtain ⟨f,hf,rfl⟩ := hb
      exact Subring.subset_closure (.inr ⟨_,⟨⟨f,hf⟩,rfl⟩,map_fraction e s j hj f⟩)
  refine bound_preimage j W U V X (algebraMap A S t) (algebraMap A S w)
    hU (hU (hAU _ ht)) (hAU _ hw) (fun _ hy => hW hy) hV ?_ ?_ hR ?_ hX (Set.finite_range _) ?_
  · rintro x ⟨b,hb,hb'⟩
    obtain ⟨a,rfl,rfl⟩ := reflect_coeff e s j hj he hs t u hu hcond x b hb'
    exact P.algebraMap_mem_locSubring _ _ _ ((hr a).mp hb)
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,ha⟩ := hcond b
    have ha' : a ∈ P.ringOfDefinition := (hr a).mp (ha.symm ▸ hcond' b hb)
    refine ⟨_,P.algebraMap_mem_locSubring _ _ _ ha',?_⟩
    rw [hj,hj,ha,map_mul]
  · intro x
    obtain ⟨a,y,hxy⟩ := split_fraction s t u hu x
    obtain ⟨m,hm⟩ := hA a
    obtain ⟨n,hn⟩ := hR (j y)
    have hw' := hAU _ hw
    refine ⟨m+n, _,U.mul_mem (U.pow_mem hw' n) (hAU _ hm),_,
      V.mul_mem (V.pow_mem (hU hw') m) hn,?_⟩
    rw [hxy,map_add,map_mul,map_mul,map_pow,map_mul,map_pow,pow_add]
    ring
  · rintro _ ⟨⟨f,hf⟩,rfl⟩
    obtain ⟨a,ha,heq⟩ := hh f hf
    obtain ⟨n,hn⟩ := fraction_nilpotent (S := S) s t f a heq
    refine ⟨_,hAU _ ha,n,?_⟩
    simpa only [map_pow,map_sub] using map_dvd j hn

end
end LocalPerfectoid.Fibres.Control
