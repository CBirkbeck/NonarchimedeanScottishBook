module

public import LocalPerfectoid.Shared.FibreStableAlgebra
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The conductor at rational neighbourhoods of the origin

A nonunit conductor in the completed chart gives a bound on the constant
terms of its fractions, already modulo the algebraic radical. In particular
the denominator is invertible modulo the conductor ideal. This uses only
polynomial approximation, without constructing a valuation or a smaller disc.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open LocalPerfectoid.Sparse TauCeti.Huber

abbrev vanishes {A : Type*} [CommRing A] (t : A) := (Ideal.span ({t} : Set A)).radical

theorem mem_vanishes {A : Type*} [CommRing A] {t x : A} :
    x ∈ vanishes t ↔ ∃ n : ℕ, t ∣ x^n := by
  simp only [vanishes,Ideal.mem_radical_iff,Ideal.mem_span_singleton]

theorem nonunit_vanishes {A C : Type*} [CommRing A] [CommRing C] (φ : A →+* C)
    {t x : A} (ht : ¬ IsUnit (φ t)) (hx : x ∈ vanishes t) : ¬ IsUnit (φ x) := by
  obtain ⟨n,y,hy⟩ := mem_vanishes.mp hx
  intro h
  have hc := h.pow n
  rw [← map_pow,hy,map_mul] at hc
  exact ht (IsUnit.mul_iff.mp hc).1

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F) (p : ℕ)

def originConstant : K →+* B g p :=
  g.C.codRestrict _ fun x => (poly g _).le_topologicalClosure (mem_C _ _ x)

@[simp] theorem originConstant_norm (a : K) : ‖originConstant g p a‖ = ‖a‖ := g.norm_C a

theorem mono_vanishes {q : ℚ} (h : Allowed p q) (hq : 0 < q) :
    mono g h ∈ vanishes (T g p) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3/q)
  have hm := (div_lt_iff₀ hq).mp hn
  have h' : Allowed p (n*q-2) := by
    refine ⟨?_,by linarith,.inl (by linarith)⟩
    refine InGrid.sub ?_ (base_allowed (base_two p)).1
    obtain ⟨k,m,hm'⟩ := h.1
    refine ⟨k,n*m,?_⟩
    rw [mul_assoc,hm']
    push_cast
    rfl
  refine mem_vanishes.mpr ⟨n,mono g h',Subtype.ext ?_⟩
  change g.X q ^ n = g.X 2 * g.X _
  rw [X_pow, ← g.X_add, add_sub_cancel]

/-- Arbitrarily good approximation by a scalar modulo the radical of (T). -/
theorem approx_mod_vanishes (x : B g p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (c : K) (e : B g p), ‖e‖ < δ ∧ x - (originConstant g p c + e) ∈ vanishes (T g p) := by
  let J := vanishes (T g p)
  let q := Ideal.Quotient.mk J
  let S := (B g p).subtype.comp (RingHom.id (B g p))
  let H := (q.comp (originConstant g p)).range.comap q
  have hall : poly g (Allowed p) ≤ H.map S := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a,rfl⟩|⟨r,hr,rfl⟩)
    · exact ⟨originConstant g p a,⟨a,rfl⟩,rfl⟩
    · refine ⟨mono g hr,?_,rfl⟩
      rcases hr.2.1.eq_or_lt with h|h
      · have h1 : mono g hr = 1 := Subtype.ext (by change g.X r = 1; rw [← h,g.X_zero])
        rw [h1]
        exact H.one_mem
      · refine ⟨0,?_⟩
        rw [map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (mono_vanishes g p hr h)).symm
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp
    (show (x:F) ∈ closure (poly g (Allowed p) : Set F) from x.property) δ hδ
  obtain ⟨b,hb,rfl⟩ := hall hz
  obtain ⟨c,hc⟩ := hb
  have h : b - originConstant g p c ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    rw [map_sub, ← show q (originConstant g p c) = q b from hc, sub_self]
  refine ⟨c,x-b,?_,?_⟩
  · rw [dist_eq_norm] at hd
    exact hd
  · rwa [show x - (originConstant g p c + (x-b)) = b - originConstant g p c by ring]

variable [IsUltrametricDist F] [CompleteSpace F]
  {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsHuberRing C] [CompleteSpace C] [T2Space C]
  (φ : B g p →+* C) (hφ : Continuous φ) (ht : ¬IsUnit (φ (T g p)))

include hφ ht in
theorem approximate_unit (s : B g p) (hs : IsUnit (φ s)) :
    ∃ u : B g p, 1-s*u ∈ vanishes (T g p) := by
  let y : C := ↑hs.unit⁻¹
  have hy : φ s * y = 1 := hs.mul_val_inv
  have ho := (isOpen_setOf_isTopologicallyNilpotent (A := C)).preimage
    (hφ.mul (continuous_const (y := y)))
  have h0 : (0 : B g p) ∈ (fun b => φ b * y) ⁻¹' {a | IsTopologicallyNilpotent a} := by
    change IsTopologicallyNilpotent (φ 0 * y)
    rw [map_zero,zero_mul]
    exact IsTopologicallyNilpotent.zero
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho _ h0
  obtain ⟨c,e,he,hj⟩ := approx_mod_vanishes g p s δ hδ
  have hc : δ ≤ ‖c‖ := by
    by_contra! h
    have hsmall : ‖originConstant g p c + e‖ < δ :=
      lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (by rw [originConstant_norm]; exact h) he)
    have hn : IsTopologicallyNilpotent (φ (originConstant g p c + e) * y) :=
      hball (by simpa [Metric.mem_ball] using hsmall)
    have hu : IsUnit (φ (s - (originConstant g p c + e)) * y) := by
      rw [map_sub,sub_mul,hy]
      exact hn.isUnit_one_sub
    exact nonunit_vanishes φ ht hj (IsUnit.mul_iff.mp hu).1
  have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hc)
  have hsmall : ‖-(originConstant g p c⁻¹ * e)‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt (norm_mul_le _ _) ?_
    rw [originConstant_norm, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hc0), mul_one]
    exact he.trans_le hc
  have := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have hu : IsUnit (originConstant g p c + e) := by
    have h := isUnit_one_sub_of_norm_lt_one hsmall
    have heq : originConstant g p c⁻¹ * (originConstant g p c + e) = 1 - -(originConstant g p c⁻¹ * e) := by
      rw [mul_add, ← map_mul, inv_mul_cancel₀ hc0, map_one,sub_neg_eq_add]
    rw [← heq] at h
    exact (IsUnit.mul_iff.mp h).2
  let u : B g p := ↑hu.unit⁻¹
  refine ⟨u,?_⟩
  have hh := (vanishes _).mul_mem_left (-u) hj
  rwa [show 1-s*u = -u*(s-(originConstant g p c+e)) by
    rw [show 1 = (originConstant g p c+e)*u from hu.mul_val_inv.symm]; ring]

include hφ ht in
omit [CompleteSpace F] in
theorem approximate_fraction (s f u : B g p) (hu : 1-s*u ∈ vanishes (T g p))
    (hsa' : IsUnit (φ s)) (x : C) (hx : IsPowerBounded x) (hxs : φ f = x * φ s) :
    ∃ a : B g p, IsPowerBounded a ∧ f-s*a ∈ vanishes (T g p) := by
  let J := vanishes (T g p)
  obtain ⟨c,e,he,hj⟩ := approx_mod_vanishes g p (f*u) 1 zero_lt_one
  let a := originConstant g p c + e
  have ha : f-s*a ∈ J := by
    rw [show f-s*a = f*(1-s*u) + s*(f*u-a) by ring]
    exact J.add_mem (J.mul_mem_left _ hu) (J.mul_mem_left _ hj)
  refine ⟨a,?_,ha⟩
  have hc : ‖c‖ ≤ 1 := by
    by_contra! h
    have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
    let b := originConstant g p c⁻¹
    have hb : IsTopologicallyNilpotent b :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        change ‖originConstant g p c⁻¹‖ < 1
        rw [originConstant_norm,norm_inv]
        exact inv_lt_one_of_one_lt₀ h)
    have hb' : IsTopologicallyNilpotent (φ b) := hb.map hφ
    let _ := tate g (Allowed p)
    have hx' : IsPowerBounded (x-φ e) := mem_powerBoundedSubring.mp <|
      (powerBoundedSubring C).sub_mem (mem_powerBoundedSubring.mpr hx)
        (mem_powerBoundedSubring.mpr ((IsPowerBounded.of_norm_le_one he.le).map_of_isTateRing hφ.continuousAt))
    have hun := (hx'.isTopologicallyNilpotent_mul hb').isUnit_one_sub
    have hc' : φ (originConstant g p c) * φ b = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0,map_one,map_one]
    apply nonunit_vanishes φ ht ha
    have hEq : φ (f-s*a) * (-(φ b)) = φ s * (1 - (x-φ e)*φ b) := by
      dsimp [a]
      rw [map_sub,map_mul,map_add,hxs]
      linear_combination φ s * hc'
    exact (IsUnit.mul_iff.mp (hEq.symm ▸ hsa'.mul hun)).1
  exact IsPowerBounded.of_norm_le_one ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (by rw [originConstant_norm]; exact hc) he.le))

end
end LocalPerfectoid.Fibres
