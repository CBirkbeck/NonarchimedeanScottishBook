module

public import LocalPerfectoid.Shared.AdicTowerPoints
public import LocalPerfectoid.Shared.AdicTowerDensity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Density of the punctured disc and the separation estimate

All points over T = 0 are the origin. Near the origin we have arbitrarily
small scaled Gauss points, at which every function on the prescribed open
is bounded away from a solution to T y = TU.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section

open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open Classical Filter Topology TopologicalSpace Weight ScottishBook.Tower

variable {p : ℕ} {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  [IsUltrametricDist F] [CompleteSpace F] (g : GaussMap K ℚ F)

local instance instTate' (p : ℕ) : IsTateRing (B g p) := tate g (Allowed p)

omit [IsUltrametricDist F] in
theorem scale_T (w : Weight K p) :
    (scale g w (T g p) : F) = g.C (w.wt 2) * g.X 2 :=
  scale_X g w (base_allowed (base_two p))

omit [IsUltrametricDist F] in
theorem scale_TU (w : Weight K p) :
    (scale g w (TU g p) : F) = g.C (w.wt 3) * g.X 3 :=
  scale_X g w (by simpa using allowed_nat p 3 (by decide))

omit [IsUltrametricDist F] in
theorem scale_scalar (w : Weight K p) (c : K) :
    scale g w (scalar g p c) = scalar g p c :=
  Subtype.ext (scale_C g w c)

theorem zeroPt_T (p : ℕ) : T g p ∈ (zeroPt g p).val.supp := by
  rw [mem_supp_iff,zeroPt_le,map_zero,norm_zero,norm_le_zero_iff]
  apply Subtype.ext
  rw [scale_T]
  simp [origin]

variable [Fact p.Prime]

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem mono_supp {q : ℚ} (hq : Allowed p q) (hq0 : q ≠ 0)
    (I : Ideal (B g p)) [I.IsPrime] (ht : T g p ∈ I) : mono g hq ∈ I := by
  let f := Ideal.Quotient.mk I
  have hm : Base p (q+q) := ⟨add_nonneg hq.2.1 hq.2.1, by
    rw [show (q+q)/2=q by ring];exact hq.1⟩
  have hk := zero_even g f (Ideal.Quotient.eq_zero_iff_mem.mpr ht)
    (q+q) (add_pos (lt_of_le_of_ne hq.2.1 (Ne.symm hq0))
      (lt_of_le_of_ne hq.2.1 (Ne.symm hq0))) hm
  have he : even g hm = mono g hq * mono g hq := Subtype.ext (g.X_add q q)
  rw [he,map_mul] at hk
  exact Ideal.Quotient.eq_zero_iff_mem.mp (mul_self_eq_zero.mp hk)

theorem origin_mem (v : spa (plus g p)) (ht : T g p ∈ v.val.supp) (a : B g p) :
    a - scale g (origin K p) a ∈ v.val.supp := by
  let I := v.val.supp
  let f := Ideal.Quotient.mk I
  let σ := scale g (origin K p)
  let S := f.eqLocus (f.comp σ)
  have he (x : B g p) : x ∈ S ↔ x - σ x ∈ I := Ideal.Quotient.eq
  have hc : IsClosed (S : Set (B g p)) := by
    rw [show (S : Set (B g p)) = (fun x => x - σ x) ⁻¹' (I : Set (B g p)) from
      Set.ext fun x => he x]
    exact ((mem_spa_iff _ _).mp v.property).1.isClosed_supp.preimage
      (continuous_id.sub (continuous_scale g _))
  let E := S.map (B g p).subtype
  have hr : IsClosed (E : Set F) :=
    (poly g (Allowed p)).isClosed_topologicalClosure.isClosedMap_subtypeVal _ hc
  have hle : B g p ≤ E := by
    refine Subring.topologicalClosure_minimal _ (Subring.closure_le.mpr ?_) hr
    rintro _ (⟨c,rfl⟩|⟨q,hq,rfl⟩)
    · exact ⟨scalar g p c,(he _).mpr (by rw [scale_scalar,sub_self];exact I.zero_mem),rfl⟩
    · refine ⟨mono g hq,(he _).mpr ?_,rfl⟩
      by_cases h : q = 0
      · have heq : σ (mono g hq) = mono g hq := by
          apply Subtype.ext
          change (scale g (origin K p) ⟨_,disc_X g hq⟩ : F) = g.X q
          rw [scale_X g (origin K p) hq]
          simp [origin,h]
        rw [heq,sub_self]
        exact I.zero_mem
      · have heq : σ (mono g hq) = 0 := by
          apply Subtype.ext
          change (scale g (origin K p) ⟨_,disc_X g hq⟩ : F) = 0
          rw [scale_X g (origin K p) hq]
          simp [origin,h]
        rw [heq,sub_zero]
        exact mono_supp g hq h I ht
  obtain ⟨x,hx,heq⟩ := hle a.property
  exact (he a).mp ((show x = a from Subtype.ext heq) ▸ hx)

theorem origin_val (v : spa (plus g p)) (ht : T g p ∈ v.val.supp) (a : B g p) :
    v.val.valuation a = v.val.valuation (scale g (origin K p) a) := by
  have h := origin_mem g v ht a
  rw [supp_eq_valuation_supp,Valuation.mem_supp_iff] at h
  simpa using v.val.valuation.map_add_of_left_eq_zero
    (y := scale g (origin K p) a) h

omit [CompleteSpace F] [Fact p.Prime] in
theorem v_lt_scalar {c : K} (hc : c ≠ 0) (v : spa (plus g p)) (a : B g p)
    (ha : ‖a‖ < ‖c‖) :
    v.val.valuation a < v.val.valuation (scalar g p c) := by

  have hnil : IsTopologicallyNilpotent (a * scalar g p c⁻¹) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    change ‖(a:F) * g.C c⁻¹‖ < 1
    rw [norm_mul,g.norm_C,norm_inv,← div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr hc)]
    exact ha
  have hd := ((isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
    ).lt_one_of_isTopologicallyNilpotent hnil
  have he : a * scalar g p c⁻¹ * scalar g p c = a := by
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,mul_one]


  calc
    _ = v.val.valuation (a * scalar g p c⁻¹ * scalar g p c) := congrArg _ he.symm
    _ < _ := by
      rw [map_mul]
      exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (v_scalar g hc v)) hd


theorem eq_zeroPt (v : spa (plus g p)) (ht : T g p ∈ v.val.supp) :
    v = zeroPt g p := by
  apply Subtype.ext
  apply ValuationSpectrum.ext
  apply ValuativeRel.ext
  refine funext₂ fun a b => propext ?_
  rw [zeroPt_le,← valuation_le_iff,origin_val g v ht a,origin_val g v ht b]
  let ψ := scale g (origin K p)
  constructor
  · intro h
    by_contra! hn
    have ha := (norm_nonneg _).trans_lt hn
    obtain ⟨c,hc⟩ := scalar_approx g a ha
    have he : ‖ψ a‖ = ‖c‖ :=
      (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hc).trans (g.norm_C c)
    have hc0 : c ≠ 0 := norm_pos_iff.mp (ha.trans_eq he)
    rw [v_eq_scalar g hc0 v _ (hc.trans_eq he)] at h
    exact not_lt.mpr h (v_lt_scalar g hc0 v _ (hn.trans_eq he))
  · intro h
    rcases eq_or_ne (ψ b) 0 with hb|hb
    · change ‖ψ a‖ ≤ ‖ψ b‖ at h
      rw [hb,norm_zero,norm_le_zero_iff] at h
      exact le_of_eq (congrArg v.val.valuation (h.trans hb.symm))
    have hb' := norm_pos_iff.mpr hb
    obtain ⟨c,hc⟩ := scalar_approx g b hb'
    have he : ‖ψ b‖ = ‖c‖ :=
      (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hc).trans (g.norm_C c)
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hb'.trans_eq he)
    rw [v_eq_scalar g hc0 v _ (hc.trans_eq he)]
    exact v_le_scalar g hc0 v _ (h.trans he.le)

theorem gauss_away (P : Powers K p) (hP : ‖P.val 1‖ < 1) (n : ℕ) :
    T g p ∉ (scaleSpa g (atLevel P hP n) (gaussPt g p)).val.supp := by
  rw [mem_supp_iff,scaleSpa,spaComap_val,comap_vle,map_zero,gaussPt_le,norm_zero,norm_le_zero_iff]
  intro h
  have he := congrArg Subtype.val h
  rw [scale_T] at he
  have h2 := base_allowed (base_two p)
  have hn : (atLevel P hP n).wt 2 ≠ 0 := by
    simpa [atLevel,h2] using pow_ne_zero n (P.ne_zero h2.1)
  exact (mul_ne_zero ((map_ne_zero_iff _ g.C.injective).mpr hn) (norm_ne_zero_iff.mp (by simp))) he

theorem dense_T (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    Dense {v : spa (plus g p) | T g p ∉ v.val.supp} := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨v,hv⟩
  by_cases ht : T g p ∈ v.val.supp
  · obtain ⟨w,hw,hlt⟩ := NormedField.exists_norm_lt_one K
    let P := Powers.ofPerfect p (norm_pos_iff.mp hw)
    have hP : ‖P.val 1‖ < 1 := by simpa only [P,Powers.ofPerfect_one] using hlt
    obtain ⟨n,hn⟩ := (contracts g P hP (U := ⟨U,ho⟩) ((eq_zeroPt g v ht) ▸ hv)).exists
    exact ⟨_,hn (gaussPt g p),gauss_away g P hP n⟩
  · exact ⟨v,hv,ht⟩

end
end LocalPerfectoid.Fibres
