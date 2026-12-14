module
public import LocalPerfectoid.Questions.Q35.ResidueReal

/-! # From the actual adic conditions of Problem 35 to real-valued tests -/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology Filter
open scoped NNReal
variable {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A]
    [IsTopologicalRing B] [IsHuberRing A] [IsHuberRing B]

namespace RealLift
variable {v : A → ℝ}

theorem mem_spa (P : Pair A) (hv : IntegralVal v) (u : Aˣ) (hu : v u < 1) :
    ofValuation (val hv.1) ∈ spa P.plus := by
  refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff _).mpr ?_,?_⟩
  · apply Valuation.isContinuous_of_forall_isOpen_lt
    intro γ
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change v a < (γ:ℝ) at ha
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ((hv.1.nonneg a).trans_lt ha) hu
    let d := u ^ n
    have h : IsOpen ((fun z : A ↦ ↑d⁻¹ * (z-a)) ⁻¹' (powerBoundedSubring A : Set A)) :=
      (isOpen_powerBoundedSubring _).preimage (by fun_prop)
    filter_upwards [h.mem_nhds (show a ∈ _ from by
      simp only [Set.mem_preimage,sub_self,mul_zero]; exact zero_mem _)] with b hb
    have he := hv.2 _ (mem_powerBoundedSubring.mp hb)
    have hh : v (b-a) < (γ:ℝ) := by
      rw [← Units.mul_inv_cancel_left d (b-a),hv.1.mul]
      apply (mul_le_of_le_one_right (hv.1.nonneg _) he).trans_lt
      rw [show (d:A) = (u:A)^n by simp [d],pow hv.1]
      exact hn
    change v b < (γ:ℝ)
    have h' : val hv.1 b ≤ max (val hv.1 (b-a)) (val hv.1 a) := by
      simpa using (val hv.1).map_add (b-a) a
    exact lt_of_le_of_lt (show v b ≤ max (v (b-a)) (v a) from h') (max_lt hh ha)
  · intro a ha
    rw [vle_ofValuation,map_one]
    exact hv.2 a (P.isRingOfIntegralElements.isPowerBounded_of_mem ha)

theorem bounded (P : Pair A) (y : spa P.plus) (hv : Ultra v)
    (hy : ∀ a b, y.val.valuation a ≤ y.val.valuation b ↔ v a ≤ v b)
    (u : A) (hu : IsTopologicallyNilpotent u) (hp : 0 < v u) :
    IntegralVal v := by
  refine ⟨hv,fun a ha ↦ ?_⟩
  obtain ⟨m,hm⟩ := (isPowerBounded_iff.mp ha).exists_pow_mul_subset hu
    (P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem)
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / (v u)^m) h
  have H := ((mem_spa_iff _ _).mp y.property).2 (u^m*a^n)
    (hm (Set.mul_mem_mul rfl ⟨n,rfl⟩))
  rw [← valuation_le_iff,hy,hv.one,hv.mul,pow hv,pow hv] at H
  exact (not_lt_of_ge H) (by rw [mul_comm]; exact (div_lt_iff₀ (pow_pos hp _)).mp hn)

omit [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] in
theorem compare (hv : Ultra v) (a b : A) :
    (ofValuation (val hv)).valuation a ≤ (ofValuation (val hv)).valuation b ↔ v a ≤ v b :=
  (isEquiv_valuation_ofValuation (val hv)) a b

end RealLift

open RealLift
variable {P : Pair A} {Q : Pair B}

theorem rankPreserving_of_residueIsos (f : P.Hom Q) (hbij : Function.Bijective f.spaComap)
    (he : ResidueIsos f) (u : Aˣ) (hu : IsTopologicallyNilpotent (u:A)) :
    RankPreserving f.toRingHom u := by
  constructor
  · intro v hv hp hl
    let x : spa P.plus := ⟨_,RealLift.mem_spa P hv u hl⟩
    obtain ⟨y,hy⟩ := hbij.surjective x
    have hxy : ValuationSpectrum.comap f.toRingHom y.val = x.val :=
      (f.spaComap_val _).symm.trans (congrArg Subtype.val hy)
    have hc (a b : A) : y.val.valuation (f.toRingHom a) ≤ y.val.valuation (f.toRingHom b)
        ↔ v a ≤ v b := (valuation_map_le_iff hxy a b).trans (RealLift.compare hv.1 a b)
    obtain ⟨w,hw,hcmp,hm,huniq⟩ := RealLift.extension f.toRingHom y.val.valuation hv.1 hc
      (fun b hb ↦ he.approx y b b hb)
    refine ⟨w,⟨RealLift.bounded Q y hw hcmp (f.toRingHom u)
      (hu.map f.continuous_toRingHom) (by rw [hm]; exact hp),hm⟩,?_⟩
    rintro w' ⟨hw',hm'⟩
    let u' := Units.map f.toRingHom.toMonoidHom u
    let z : spa Q.plus := ⟨_,RealLift.mem_spa Q hw' u' (by
      change w' (f.toRingHom u) < 1
      rw [hm']; exact hl)⟩
    have hz : f.spaComap z = x := by
      apply Subtype.ext
      rw [f.spaComap_val]
      change ValuationSpectrum.comap _ (ofValuation (val hw'.1)) = ofValuation (val hv.1)
      rw [comap_ofValuation]
      apply ofValuation_eq_of_isEquiv
      intro a b
      change w' (f.toRingHom a) ≤ w' (f.toRingHom b) ↔ v a ≤ v b
      rw [hm',hm']
    apply huniq _ hw'.1 _ hm'
    rw [← hbij.injective (hz.trans hy.symm)]
    exact RealLift.compare hw'.1
  · intro w hw _ hl b ε hε
    let u' := Units.map f.toRingHom.toMonoidHom u
    let y : spa Q.plus := ⟨_,RealLift.mem_spa Q hw u' hl⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hl
    have hr : y.val.valuation ((u':B)^n) ≠ 0 := ((u'.isUnit.pow n).map y.val.valuation).ne_zero
    obtain ⟨a,c,hc⟩ := he.approx y b _ hr
    have H := (not_le.mp fun h ↦ (not_le_of_gt hc) ((RealLift.compare hw.1 _ _).mpr h))
    refine ⟨a,c,H.trans_le ?_⟩
    rw [hw.1.mul,RealLift.pow hw.1]
    exact mul_le_mul_of_nonneg_right hn.le (hw.1.nonneg _)

end LocalPerfectoid.ScottishBook.Obstruction
end
