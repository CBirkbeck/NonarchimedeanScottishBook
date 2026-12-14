module

public import LocalPerfectoid.Shared.AdicTowerScale
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Comap
public import TauCeti.RingTheory.Valuation.Continuous.Valued
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Scaling the whole adic spectrum into a neighbourhood of the origin

Use the actual rational opens of Tau Ceti's adic spectrum, allowing all ranks.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section

open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open Classical Filter Topology TopologicalSpace Weight

variable {p : ℕ} {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  [IsUltrametricDist F] (g : GaussMap K ℚ F)

local instance instTate (p : ℕ) : IsTateRing (B g p) := tate g (Allowed p)

abbrev plus (p : ℕ) := powerBoundedSubring (B g p)

def scalar (p : ℕ) : K →+* B g p :=
  g.C.codRestrict (B g p) (fun c => (poly g _).le_topologicalClosure (mem_C g _ c))

omit [IsUltrametricDist F] in
@[simp] theorem scalar_val (c : K) : (scalar g p c : F) = g.C c := rfl

omit [IsUltrametricDist F] in
@[simp] theorem norm_scalar (c : K) : ‖scalar g p c‖ = ‖c‖ := g.norm_C c

theorem mem_plus_iff (a : B g p) : a ∈ plus g p ↔ ‖a‖ ≤ 1 := by
  obtain ⟨w,hw,hlt⟩ := NormedField.exists_norm_lt_one K
  have hp : IsPseudoUniformizer (g.C w) := isPseudoUniformizer_iff_norm_lt_one.mpr
    ⟨norm_pos_iff.mp (by rw [g.norm_C]; exact hw),by simpa⟩
  have hm : g.C w ∈ B g p := (scalar g p w).property
  rw [plus,mem_powerBoundedSubring,← (B g p).isPowerBounded_coe_iff hp hm,
    isPowerBounded_iff_norm_le_one]
  rfl

def gaussPt (p : ℕ) : spa (plus g p) :=
  ⟨ofValuation (Valuation.comap (B g p).subtype NormedField.valuation),
    (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff _).mpr
      (Valuation.IsContinuous.comap continuous_subtypeVal isContinuous_normedField_valuation),
      fun a ha => by
        rw [vle_ofValuation,map_one]
        change ‖(a:F)‖₊ ≤ 1
        rw [← NNReal.coe_le_coe,coe_nnNorm,NNReal.coe_one]
        exact (mem_plus_iff g _).mp ha⟩⟩

theorem gaussPt_le (a b : B g p) :
    (gaussPt g p).val.toValuativeRel.vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  rw [gaussPt,Subtype.coe_mk,vle_ofValuation]
  exact NNReal.coe_le_coe.symm

variable [CompleteSpace F]

theorem scale_plus (w : Weight K p) (a : B g p) (ha : a ∈ plus g p) :
    scale g w a ∈ plus g p :=
  (mem_plus_iff g _).mpr ((scale_norm_le _ _ _).trans ((mem_plus_iff g _).mp ha))

def scaleSpa (w : Weight K p) : spa (plus g p) → spa (plus g p) :=
  spaComap (scale g w) (continuous_scale g w) _ _ (scale_plus g w)

def zeroPt (p : ℕ) := scaleSpa g (origin K p) (gaussPt g p)

theorem zeroPt_le (a b : B g p) :
    (zeroPt g p).val.toValuativeRel.vle a b ↔
      ‖scale g (origin K p) a‖ ≤ ‖scale g (origin K p) b‖ := by
  rw [zeroPt,scaleSpa,spaComap_val,comap_vle,gaussPt_le]

omit [CompleteSpace F] in
theorem v_scalar {c : K} (hc : c ≠ 0) (v : spa (plus g p)) :
    v.val.valuation (scalar g p c) ≠ 0 := by
  have hu := (isUnit_iff_ne_zero.mpr hc).map (scalar g p)
  exact (hu.map v.val.valuation).ne_zero

omit [CompleteSpace F] in
theorem v_le_scalar {c : K} (hc : c ≠ 0) (v : spa (plus g p)) (a : B g p)
    (ha : ‖a‖ ≤ ‖c‖) :
    v.val.valuation a ≤ v.val.valuation (scalar g p c) := by
  have h : a * scalar g p c⁻¹ ∈ plus g p := by
    rw [mem_plus_iff]
    change ‖(a:F) * g.C c⁻¹‖ ≤ 1
    rw [norm_mul, g.norm_C, norm_inv,← div_eq_mul_inv]
    exact div_le_one_of_le₀ ha (norm_nonneg _)
  have hd := valuation_le_one_of_mem_spa v.property h
  have he : a * scalar g p c⁻¹ * scalar g p c = a := by
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,mul_one]
  calc
    _ = v.val.valuation (a * scalar g p c⁻¹ * scalar g p c) := congrArg _ he.symm
    _ ≤ _ := by rw [map_mul]; exact mul_le_of_le_one_left' hd

omit [CompleteSpace F] in
theorem v_eq_scalar {c : K} (hc : c ≠ 0) (v : spa (plus g p)) (a : B g p)
    (ha : ‖a - scalar g p c‖ < ‖c‖) :
    v.val.valuation a = v.val.valuation (scalar g p c) := by
  let z := a - scalar g p c
  have hnil : IsTopologicallyNilpotent (z * scalar g p c⁻¹) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    change ‖(z:F) * g.C c⁻¹‖ < 1
    rw [norm_mul,g.norm_C,norm_inv,← div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr hc)]
    exact ha
  have hd := ((isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
    ).lt_one_of_isTopologicallyNilpotent hnil
  have he : z * scalar g p c⁻¹ * scalar g p c = z := by
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,mul_one]
  apply Valuation.map_eq_of_sub_lt
  change v.val.valuation z < _
  calc
    _ = v.val.valuation (z * scalar g p c⁻¹ * scalar g p c) := congrArg _ he.symm
    _ < _ := by
      rw [map_mul]
      exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (v_scalar g hc v)) hd

variable [Fact p.Prime] (P : Powers K p) (hP : ‖P.val 1‖ < 1)

theorem contracts_basic {s : B g p} {N : Finset (B g p)}
    (h : zeroPt g p ∈ spaBasicOpen (plus g p) N s) :
    ∀ᶠ n in atTop, ∀ v, scaleSpa g (atLevel P hP n) v ∈ spaBasicOpen (plus g p) N s := by
  obtain ⟨_,hN,hs⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp h)
  let ψ := scale g (origin K p)
  let φ n := scale g (atLevel P hP n)
  have hp : 0 < ‖ψ s‖ := by
    rw [zeroPt_le,map_zero,norm_zero] at hs
    exact lt_of_not_ge hs
  obtain ⟨c,hc⟩ := scalar_approx g s hp
  have he : ‖ψ s‖ = ‖c‖ :=
    (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hc).trans (g.norm_C c)
  have hc0 : c ≠ 0 := norm_pos_iff.mp (he ▸ hp)
  have hs' : ∀ᶠ n in atTop, ‖φ n s - scalar g p c‖ < ‖c‖ := by
    exact ((tendsto_scale g P hP s).sub (tendsto_const_nhds (x := scalar g p c))).norm.eventually (p := fun x => x < ‖c‖)
      (gt_mem_nhds (show ‖ψ s - scalar g p c‖ < ‖c‖ from lt_of_lt_of_eq hc he))
  have hN' : ∀ᶠ n in atTop, ∀ a ∈ N, ‖φ n a‖ ≤ ‖c‖ := by
    apply N.eventually_all.mpr
    intro a ha
    have hb : ‖ψ a‖ ≤ ‖c‖ := ((zeroPt_le g a s).mp (hN a ha)).trans he.le
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_scale g P hP a) _ (norm_pos_iff.mpr hc0)]
      with n hn
    have hu := IsUltrametricDist.norm_add_le_max (φ n a - ψ a) (ψ a)
    rw [sub_add_cancel] at hu
    rw [dist_eq_norm] at hn
    exact hu.trans (max_le hn.le hb)
  filter_upwards [hs',hN'] with n hs' hN' v
  refine mem_spaBasicOpen.mpr ((mem_rationalSubset_iff _ _ _ _).mpr
    ⟨(scaleSpa g (atLevel P hP n) v).property,fun a ha => ?_,?_⟩)
  · rw [scaleSpa,spaComap_val,comap_vle,← valuation_le_iff,v_eq_scalar g hc0 v _ hs']
    exact v_le_scalar g hc0 v _ (hN' a ha)
  · rw [scaleSpa,spaComap_val,comap_vle,map_zero,← valuation_le_iff,map_zero,
      v_eq_scalar g hc0 v _ hs']
    exact not_le.mpr (pos_iff_ne_zero.mpr (v_scalar g hc0 v))

theorem contracts {U : Opens ↥(spa (plus g p))} (h : zeroPt g p ∈ U) :
    ∀ᶠ n in atTop, ∀ v, scaleSpa g (atLevel P hP n) v ∈ U := by
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B g p)
  obtain ⟨_,_,hx,hsub⟩ := exists_presentation_mem_spaBasicOpen_le Q h
  exact (contracts_basic g P hP hx).mono fun _ hk v => hsub (hk v)

end
end LocalPerfectoid.Fibres
