module

public import LocalPerfectoid.Shared.RationalChart
public import LocalPerfectoid.Shared.SparseElements
public import LocalPerfectoid.Shared.Common
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Eight rational domains for the sparse ring

The valuation argument uses only the three coordinate identities, a unit w
tending to zero under powers, and the ultrametric inequality. It works at all
ranks. The completed rings are those in the rational chart definition.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid

universe u

/-- A complete Hausdorff uniform Tate ring of characteristic p which fails to
be perfectoid, but admits a finite rational cover by perfectoid localisations.
We test the cover on all continuous valuations, including those of higher rank. -/
def ExistsCharExample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (A : Type u) (_r : CommRing A) (_ch : CharP A p) (_us : UniformSpace A)
    (_a : IsUniformAddGroup A) (_i : IsTopologicalRing A) (_t : IsTateRing A)
    (_c : CompleteSpace A) (_s : T2Space A),
    IsUniform A ∧ ¬ IsPerfectoidTateRing p A ∧
      ∃ (P : PairOfDefinition A) (ι : Type) (_ : Fintype ι) (c : ι → RationalChart A),
        (∀ i, (c i).Perfectoid P p) ∧
        ∀ (Γ : Type u) [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ] (v : Valuation A Γ),
          v.IsContinuous → ∃ i, (c i).Contains v

/-- Testing valuations in the universe of the base ring suffices for all
ordered value groups in any universe. Replace a valuation by the canonical
one for its valuative relation, which preserves continuity and all comparisons. -/
theorem RationalChart.cover_all {A : Type u} [CommRing A] [TopologicalSpace A]
    {ι : Type*} (c : ι → RationalChart A)
    (h : ∀ (Γ : Type u) [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ]
      (v : Valuation A Γ), v.IsContinuous → ∃ i, (c i).Contains v)
    {Δ : Type*} [LinearOrderedCommGroupWithZero Δ] (v : Valuation A Δ)
    (hv : v.IsContinuous) : ∃ i, (c i).Contains v := by
  let := ValuativeRel.ofValuation v
  have he := ValuativeRel.isEquiv_ofValuation v
  obtain ⟨i, h₁, h₂⟩ := h _ (ValuativeRel.valuation A) (he.isContinuous_iff.mp hv)
  exact ⟨i, he.eq_zero.ne.mpr h₁, fun x hx => he.le_iff_le.mpr (h₂ x hx)⟩

/-- Each of X and Y represents a *numerator*, respectively P X^σ and Q Y^τ.
The chart denominators need not be units in the original ring. -/
structure CoverData (A : Type*) [CommRing A] where
  P : A
  Q : A
  w : Aˣ
  X : Bool → A
  Y : Bool → A
  pq : P + Q = (w : A) ^ 2
  xmul : X true * X false = P ^ 2
  ymul : Y true * Y false = Q ^ 2

namespace CoverData

variable {A : Type u} [CommRing A] (C : CoverData A)

def inner (w : Aˣ) (r x : A) : RationalChart A := by
  classical
  refine ⟨r, {(w : A)^2, r^2 * ↑w⁻¹, x}, ?_⟩
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) (w.isUnit.pow 2)

def innerP (s : Bool) : RationalChart A := inner C.w C.P (C.X s)
def innerQ (s : Bool) : RationalChart A := inner C.w C.Q (C.Y s)

def outer (s t : Bool) : RationalChart A := by
  classical
  let T : Finset A := {↑C.w * C.P, ↑C.w * C.Q, C.X s * C.Q, C.P * C.Y t}
  refine ⟨C.P * C.Q, T, ?_⟩
  have h : ↑C.w * C.P + ↑C.w * C.Q ∈ Ideal.span (T : Set A) :=
    add_mem (Ideal.subset_span (by simp [T])) (Ideal.subset_span (by simp [T]))
  rw [← mul_add, C.pq] at h
  exact Ideal.eq_top_of_isUnit_mem _ h (C.w.isUnit.mul (C.w.isUnit.pow 2))

@[simp] theorem den_innerP (s : Bool) : (C.innerP s).den = C.P := rfl
@[simp] theorem den_innerQ (s : Bool) : (C.innerQ s).den = C.Q := rfl
@[simp] theorem den_outer (s t : Bool) : (C.outer s t).den = C.P * C.Q := rfl

@[simp] theorem nums_innerP (s : Bool) (x : A) :
    x ∈ (C.innerP s).nums ↔ x = (C.w : A)^2 ∨ x = C.P^2 * ↑C.w⁻¹ ∨ x = C.X s := by
  classical
  simp [innerP, inner]

@[simp] theorem nums_innerQ (s : Bool) (x : A) :
    x ∈ (C.innerQ s).nums ↔ x = (C.w : A)^2 ∨ x = C.Q^2 * ↑C.w⁻¹ ∨ x = C.Y s := by
  classical
  simp [innerQ, inner]

@[simp] theorem nums_outer (s t : Bool) (x : A) :
    x ∈ (C.outer s t).nums ↔ x = ↑C.w * C.P ∨ x = ↑C.w * C.Q ∨
      x = C.X s * C.Q ∨ x = C.P * C.Y t := by
  classical
  simp [outer]

/-- Two P charts, two Q charts and four outer charts. -/
abbrev Index := Bool ⊕ Bool ⊕ (Bool × Bool)

theorem card_index : Fintype.card Index = 8 := by decide

def chart : Index → RationalChart A
  | .inl s => C.innerP s
  | .inr (.inl t) => C.innerQ t
  | .inr (.inr (s,t)) => C.outer s t

section Valuations

variable {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ]
    (v : Valuation A Γ)

omit [Nontrivial Γ] in
private theorem choose_sign (r : A) (x : Bool → A) (h : x true * x false = r ^ 2) :
    ∃ s, v (x s) ≤ v r := by
  rcases le_or_gt (v (x true)) (v r) with h₁|h₁
  · exact ⟨true, h₁⟩
  refine ⟨false, le_of_not_gt fun h₂ => ?_⟩
  have lt : v r * v r < v (x true) * v (x false) :=
    (mul_le_mul_of_nonneg_right h₁.le zero_le).trans_lt
      (mul_lt_mul_of_pos_left h₂ (zero_le.trans_lt h₁))
  rw [← map_mul v (x true) (x false), h, map_pow, sq] at lt
  exact lt.false

omit [Nontrivial Γ] in
private theorem inner_bound (w : Aˣ) (r : A) (h : v r ≤ v (w : A)) :
    v (r ^ 2 * ↑w⁻¹) ≤ v r := by
  rw [map_mul, map_pow, sq, mul_assoc]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ v (↑w⁻¹ : A) from zero_le)
  rw [← map_mul v (w : A) (↑w⁻¹ : A), Units.mul_inv, map_one] at hh
  exact (mul_le_mul_of_nonneg_left hh zero_le).trans_eq (mul_one _)

theorem valuation_cover (hw : v (C.w : A) ≤ 1) :
    ∃ i, (C.chart i).Contains v := by
  obtain ⟨s, hs⟩ := choose_sign v _ _ C.xmul
  obtain ⟨t, ht⟩ := choose_sign v _ _ C.ymul
  have h0 : v ((C.w : A)^2) ≠ 0 := ((C.w.isUnit.pow 2).map v).ne_zero
  have hπ : v ((C.w : A)^2) ≤ v (C.w : A) := by
    rw [map_pow, sq]
    exact (mul_le_mul_of_nonneg_left hw zero_le).trans_eq (mul_one _)
  have hm : v ((C.w : A)^2) ≤ max (v C.P) (v C.Q) := C.pq ▸ v.map_add C.P C.Q
  rcases le_or_gt (max (v C.P) (v C.Q)) (v (C.w : A)) with hlo|hhi
  · rcases le_max_iff.mp hm with h|h
    · refine ⟨.inl s, (pos_iff_ne_zero.mpr h0 |>.trans_le h).ne', ?_⟩
      intro z hz
      rcases (C.nums_innerP s z).mp hz with rfl|rfl|rfl
      · exact h
      · exact inner_bound v _ _ ((le_max_left _ _).trans hlo)
      · exact hs
    · refine ⟨.inr (.inl t), (pos_iff_ne_zero.mpr h0 |>.trans_le h).ne', ?_⟩
      intro z hz
      rcases (C.nums_innerQ t z).mp hz with rfl|rfl|rfl
      · exact h
      · exact inner_bound v _ _ ((le_max_right _ _).trans hlo)
      · exact ht
  · have he : v C.P = v C.Q := by
      rcases lt_trichotomy (v C.P) (v C.Q) with h|h|h
      · rw [max_eq_right h.le, ← v.map_add_eq_of_lt_right h, C.pq] at hhi
        exact (hhi.not_ge hπ).elim
      · exact h
      · rw [max_eq_left h.le, ← v.map_add_eq_of_lt_left h, C.pq] at hhi
        exact (hhi.not_ge hπ).elim
    rw [he, max_self] at hhi
    have hq : 0 < v C.Q := zero_le.trans_lt hhi
    have hp : v (C.w : A) ≤ v C.P := he.symm ▸ hhi.le
    refine ⟨.inr (.inr (s,t)), ?_, ?_⟩
    · change v (C.P * C.Q) ≠ 0
      rw [map_mul, he]
      exact (mul_pos hq hq).ne'
    · intro z hz
      change v z ≤ v (C.P * C.Q)
      rw [map_mul]
      rcases (C.nums_outer s t z).mp hz with rfl|rfl|rfl|rfl <;> rw [map_mul]
      · rw [mul_comm (v (C.w : A))]
        exact mul_le_mul_of_nonneg_left hhi.le zero_le
      · exact mul_le_mul_of_nonneg_right hp zero_le
      · exact mul_le_mul_of_nonneg_right hs zero_le
      · exact mul_le_mul_of_nonneg_left ht zero_le

theorem cover [TopologicalSpace A] (hw : IsTopologicallyNilpotent (C.w : A))
    (hv : v.IsContinuous) : ∃ i, (C.chart i).Contains v :=
  C.valuation_cover v (hv.lt_one_of_isTopologicallyNilpotent hw).le

end Valuations

section Bounds

variable {E : Type*} [CommRing E] [TopologicalSpace E]

/-- Cancel the common factor when a fraction is known to be power-bounded. -/
private theorem cancel_fraction (x y z : E) (hu : IsUnit (y * z)) (hy : IsUnit y)
    (hb : IsPowerBounded ((x * z) * ↑hu.unit⁻¹)) :
    IsPowerBounded (x * ↑hy.unit⁻¹) := by
  have he : z * ↑hu.unit⁻¹ = ↑hy.unit⁻¹ := by
    apply hy.mul_left_cancel
    rw [← mul_assoc]
    exact (Units.mul_inv hu.unit).trans (Units.mul_inv hy.unit).symm
  rwa [mul_assoc, he] at hb

private theorem inner_fraction (φ : A →+* E) (w : Aˣ) (r : A)
    (hu : IsUnit (φ r)) (hb : IsPowerBounded (φ (r^2 * ↑w⁻¹) * ↑hu.unit⁻¹)) :
    IsPowerBounded (φ r * ↑(Units.map φ.toMonoidHom w)⁻¹) := by
  have h : φ (↑w⁻¹ : A) = ↑(Units.map φ.toMonoidHom w)⁻¹ := rfl
  have he : φ r * φ r * (↑(Units.map φ.toMonoidHom w)⁻¹ : E) * ↑hu.unit⁻¹ =
      φ r * (↑(Units.map φ.toMonoidHom w)⁻¹ : E) * (φ r * ↑hu.unit⁻¹) := by ac_rfl
  rw [map_mul, h, map_pow, sq, he, show φ r * ↑hu.unit⁻¹ = 1 from Units.mul_inv hu.unit,
    mul_one] at hb
  exact hb

theorem innerP_bounds (s : Bool) (φ : A →+* E)
    (hu : IsUnit (φ (C.innerP s).den))
    (hb : ∀ x ∈ (C.innerP s).nums, IsPowerBounded (φ x * ↑hu.unit⁻¹)) :
    IsPowerBounded (φ C.P * ↑(Units.map φ.toMonoidHom C.w)⁻¹) ∧
      IsPowerBounded (φ (C.X s) * ↑hu.unit⁻¹) :=
  ⟨inner_fraction φ C.w C.P hu (hb _ (by simp)), hb _ (by simp)⟩

theorem innerQ_bounds (s : Bool) (φ : A →+* E)
    (hu : IsUnit (φ (C.innerQ s).den))
    (hb : ∀ x ∈ (C.innerQ s).nums, IsPowerBounded (φ x * ↑hu.unit⁻¹)) :
    IsPowerBounded (φ C.Q * ↑(Units.map φ.toMonoidHom C.w)⁻¹) ∧
      IsPowerBounded (φ (C.Y s) * ↑hu.unit⁻¹) :=
  ⟨inner_fraction φ C.w C.Q hu (hb _ (by simp)), hb _ (by simp)⟩

theorem outer_bounds (s t : Bool) (φ : A →+* E)
    (hu : IsUnit (φ (C.outer s t).den))
    (hb : ∀ x ∈ (C.outer s t).nums, IsPowerBounded (φ x * ↑hu.unit⁻¹)) :
    ∃ (hP : IsUnit (φ C.P)) (hQ : IsUnit (φ C.Q)),
      IsPowerBounded (φ (C.X s) * ↑hP.unit⁻¹) ∧
      IsPowerBounded (φ (C.Y t) * ↑hQ.unit⁻¹) := by
  have hx := hb (C.X s * C.Q) (by simp)
  have hy := hb (C.P * C.Y t) (by simp)
  rw [den_outer, map_mul] at hu
  obtain ⟨hp, hq⟩ := IsUnit.mul_iff.mp hu
  refine ⟨hp, hq, ?_, ?_⟩
  · apply cancel_fraction (φ (C.X s)) _ _ hu hp
    simpa only [map_mul, den_outer] using hx
  · have h' : IsUnit (φ C.Q * φ C.P) := by rwa [mul_comm]
    apply cancel_fraction (φ (C.Y t)) _ _ h' hq
    simpa only [map_mul, den_outer, mul_comm (φ C.P)] using hy

/-- A bounded quotient by a topologically nilpotent unit forces the original
element to be topologically nilpotent. -/
theorem nil_of_bound [TopologicalSpace A] (φ : A →+* E) (hφ : Continuous φ)
    (hw : IsTopologicallyNilpotent (C.w : A)) {x : A}
    (hb : IsPowerBounded (φ x * ↑(Units.map φ.toMonoidHom C.w)⁻¹)) :
    IsTopologicallyNilpotent (φ x) := by
  have h := hb.isTopologicallyNilpotent_mul (hw.map hφ)
  have he : (↑(Units.map φ.toMonoidHom C.w)⁻¹ : E) * φ C.w = 1 :=
    Units.inv_mul (Units.map φ.toMonoidHom C.w)
  rwa [mul_assoc, he, mul_one] at h

end Bounds

/-- Assemble the actual finite rational cover and the global obstruction. -/
theorem toExample (p : ℕ) [Fact p.Prime] [CharP A p] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] (P : PairOfDefinition A)
    (hw : IsTopologicallyNilpotent (C.w : A))
    (huni : IsUniform A) (hnot : ¬ IsPerfectoidTateRing p A)
    (hP : ∀ s, (C.innerP s).Perfectoid P p)
    (hQ : ∀ t, (C.innerQ t).Perfectoid P p)
    (hPQ : ∀ s t, (C.outer s t).Perfectoid P p) :
    ExistsCharExample.{u} p := by
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, huni, hnot, P, Index, inferInstance, C.chart, ?_, ?_⟩
  · rintro (s|t|⟨s,t⟩)
    · exact hP s
    · exact hQ t
    · exact hPQ s t
  · intro Γ _ _ v hv
    exact C.cover v hw hv

end CoverData

namespace Coords.Model

variable {F : Type*} [NontriviallyNormedField F] {p : ℕ} [Fact p.Prime]
    {A : Coords F p} (M : A.Model)

def unitW : A.ringˣ :=
  ⟨⟨M.w, A.scalar_mem M.mem⟩, ⟨M.w⁻¹, A.scalar_mem (A.K.inv_mem M.mem)⟩,
   Subtype.ext (mul_inv_cancel₀ M.ne), Subtype.ext (inv_mul_cancel₀ M.ne)⟩

@[simp] theorem coe_unitW : ((M.unitW : A.ring) : F) = M.w := rfl

theorem nil_unitW : IsTopologicallyNilpotent (M.unitW : A.ring) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(M.unitW : A.ring)‖ < 1 from M.small)

/-- The eight chart coordinates lie in the sparse ring itself. -/
def data : CoverData A.ring where
  P := A.elP
  Q := A.elQ
  w := M.unitW
  X := A.elX
  Y := A.elY
  pq := Subtype.ext M.pq
  xmul := A.elX_mul
  ymul := A.elY_mul

end Coords.Model

end LocalPerfectoid.Sparse

