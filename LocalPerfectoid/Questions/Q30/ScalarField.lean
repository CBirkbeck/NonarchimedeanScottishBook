module

public import LocalPerfectoid.Questions.Q30.Difference
public import LocalPerfectoid.Questions.Q30.ThirtyNextChart

/-!
# A common scalar field for the graph algebras

The part of the ordinary annulus supported on the π-axis is a closed field.
Its simultaneous constants for all graph derivatives embed isometrically into
the global graph and every constrained interval. This gives the scalar field
needed for Banach open mapping without imposing any norm on the residue field.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open UniformSpace Graph Correction Radii
open scoped Classical

variable {F : Type} [Field F] {l r : ℝ}

namespace Scalars

def axis (i : Exp) : Prop := i.2 = 0

theorem weight (l r u v : ℝ) (i : Exp) (hi : axis i) : W l r i ≤ W u v i := by
  simp [W, wt, show i.2 = 0 from hi]

theorem coeff (x : Poly (Residue F) a b) (i : Exp) :
    cf (projPoly axis a b x) i = if axis i then cf x i else 0 :=
  Finsupp.filter_apply axis (cf x) i

theorem fix_mul (x y : Base F) :
    keep axis (keep axis x * keep axis y) = keep axis x * keep axis y := by
  have hc : Continuous (keep axis : Base F →+ Base F) := proj_cont _
  refine Completion.induction_on₂ x y (isClosed_eq
    (hc.comp ((hc.comp continuous_fst).mul (hc.comp continuous_snd)))
    ((hc.comp continuous_fst).mul (hc.comp continuous_snd))) ?_
  intro u v
  unfold keep
  rw [proj_coe, proj_coe, ← Completion.coe_mul, proj_coe]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  let U := projPoly axis a b u
  let V := projPoly axis a b v
  change cf (projPoly axis a b (U * V)) i = cf (U * V) i
  rw [coeff]
  split
  · rfl
  rename_i hi
  symm
  by_contra h
  obtain ⟨j, hj, t, ht, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset (U : AddMonoidAlgebra (Residue F) Exp) V
      (Finsupp.mem_support_iff.mpr h))
  have hj' : axis j := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) ((coeff u j).trans (ite_eq_right h))
  have ht' : axis t := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp ht) ((coeff v t).trans (ite_eq_right h))
  exact hi (show j.2 + t.2 = 0 by rw [show j.2 = 0 from hj', show t.2 = 0 from ht', add_zero])

theorem keep_term {i : Exp} (hi : axis i) (c : Residue F) :
    keep axis (term i c : Base F) = term i c := by
  unfold keep term
  rw [proj_coe]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  change cf (projPoly axis a b (mono i c)) j = cf (mono i c : Poly (Residue F) a b) j
  rw [coeff, cf_mono]
  by_cases h : i = j
  · subst j; simp [hi]
  simp [h]

def vertical (F : Type) [Field F] : Subring (Base F) where
  carrier := {x | keep axis x = x}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' {x} hx := (map_neg _ x).trans (congrArg Neg.neg hx)
  one_mem' := by
    change keep axis (1 : Base F) = 1
    rw [← term_one]
    exact keep_term (i := 0) rfl _
  mul_mem' {x y} hx hy := by
    have h := fix_mul x y
    change keep axis x = x at hx
    change keep axis y = y at hy
    rw [hx, hy] at h
    exact h

instance : CompleteSpace (vertical F) := by
  have hc : Continuous (keep axis : Base F →+ Base F) := proj_cont _
  have : IsClosed (vertical F : Set (Base F)) := isClosed_eq hc continuous_id
  exact IsClosed.completeSpace_coe (s := (vertical F : Set (Base F)))

theorem norm_res (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (x : vertical F) :
    ‖res ha h hb x.val‖ = ‖x‖ := by
  let d := weight a b l r
  have e : proj d (res ha h hb x.val) = x.val := by
    apply ev_inj ha (h.trans hb)
    rw [ev_proj d ha (h.trans hb) le_rfl h, ev_res]
    have hh := congrArg (ev ha (h.trans hb)) (show keep axis x.val = x.val from x.property)
    unfold keep at hh
    rw [ev_proj _ ha (h.trans hb) ha (h.trans hb)] at hh
    exact hh
  exact (res_le _ _ _ _).antisymm ((congrArg norm e).symm.trans_le (proj_le _ _))

theorem norm_ev (x : vertical F) : ‖ev a_le_b le_rfl x.val‖ = ‖x‖ :=
  norm_res a_le_b le_rfl le_rfl x

theorem drop {i : Exp} (hi : ¬axis i) (c : Residue F) :
    keep axis (term i c : Fibre F b) = 0 := by
  unfold keep term
  rw [proj_coe, ← Completion.coe_zero]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  change (cf (mono i c : Poly (Residue F) b b)).filter axis j = 0
  rw [Finsupp.filter_apply, cf_mono]
  by_cases h : i = j
  · subst j; simp [hi]
  simp [h]

/-- In the irrational fibre the unique leading term still has T-exponent
zero. Its reciprocal is an approximate inverse within the closed subring. -/
theorem unit {x : vertical F} (hx : x ≠ 0) : IsUnit x := by
  let y := ev a_le_b le_rfl x.val
  have hy : y ≠ 0 := (map_ne_zero_iff _ (ev_inj _ _)).mpr (fun h ↦ hx (Subtype.ext h))
  obtain ⟨i, c, hc, he, hl⟩ := leading irrational_b hy
  have hi : axis i := by
    by_contra h
    have hk : keep axis y = y := by
      have hh := congrArg (ev a_le_b le_rfl) (show keep axis x.val = x.val from x.property)
      unfold keep at hh
      rw [ev_proj _ a_le_b le_rfl a_le_b le_rfl] at hh
      exact hh
    have ht : ‖keep axis (y - term i c)‖ < ‖y‖ := (proj_le _ _).trans_lt hl
    rw [map_sub, hk, drop h, sub_zero] at ht
    exact lt_irrefl _ ht
  have hin : axis (-i) := by
    change -i.2 = 0
    rw [show i.2 = 0 from hi, neg_zero]
  let u : vertical F := ⟨term (-i) c⁻¹, keep_term hin _⟩
  have hu : term (-i) c⁻¹ * term i c = (1 : Fibre F b) := by
    rw [term_mul, neg_add_cancel, inv_mul_cancel₀ hc, term_one]
  have hv : ‖(term (-i) c⁻¹ : Fibre F b)‖ * ‖y‖ = 1 := by
    rw [he, norm_term _ (inv_ne_zero hc), W, W, max_self, max_self, ← wt_add, neg_add_cancel]
    simp [wt]
  have hpos : 0 < ‖(term (-i) c⁻¹ : Fibre F b)‖ := by
    rw [norm_term _ (inv_ne_zero hc)]
    exact positive ..
  have hh := (norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_left hl hpos)
  rw [mul_sub, hu, hv, norm_sub_rev] at hh
  have hh' : ‖1 - u * x‖ < 1 := by
    rw [← norm_ev]
    change ‖ev a_le_b le_rfl (1 - term (-i) c⁻¹ * x.val)‖ < 1
    rw [map_sub, map_one, map_mul, ev_term]
    exact hh
  have ht := isUnit_one_sub_of_norm_lt_one hh'
  rw [sub_sub_cancel] at ht
  exact isUnit_of_mul_isUnit_right ht

/-- The common scalar ring consists of the simultaneous constants of all
the derivations in the vertical field. -/
def constants (F : Type) [Field F] : Subring (Base F) where
  carrier := {x | x ∈ vertical F ∧ ∀ i, (tests F).d i x = 0}
  zero_mem' := ⟨(vertical F).zero_mem, fun i ↦ map_zero _⟩
  one_mem' := ⟨(vertical F).one_mem, d_one _⟩
  add_mem' {x y} hx hy :=
    ⟨(vertical F).add_mem hx.1 hy.1, fun i ↦ by rw [map_add, hx.2, hy.2, add_zero]⟩
  neg_mem' {x} hx := ⟨(vertical F).neg_mem hx.1, fun i ↦ by rw [map_neg, hx.2, neg_zero]⟩
  mul_mem' {x y} hx hy :=
    ⟨(vertical F).mul_mem hx.1 hy.1, fun i ↦ by rw [(tests F).rule, hx.2, hy.2]; simp⟩

theorem constants_unit {x : constants F} (hx : x ≠ 0) : IsUnit x := by
  let y : vertical F := ⟨x.val, x.property.1⟩
  have hy : y ≠ 0 := fun h ↦ hx (Subtype.ext (congrArg (fun u : vertical F ↦ u.val) h))
  obtain ⟨z, hz⟩ := (unit hy).exists_left_inv
  have hz' : z.val * x.val = 1 := congrArg Subtype.val hz
  let w : constants F := ⟨z.val, z.property, horiz_inverse hz' x.property.2⟩
  exact isUnit_of_mul_isUnit_right (show IsUnit (w * x) from
    (show w * x = 1 from Subtype.ext hz').symm ▸ isUnit_one)

theorem universal_norm (x : constants F) : ‖ev a_le_b le_rfl x.val‖ = ‖x‖ :=
  norm_ev (⟨x.val, x.property.1⟩ : vertical F)

instance field : NontriviallyNormedField (constants F) :=
  letI : Nontrivial (constants F) := NormOneClass.nontrivial
  letI := Field.ofIsUnitOrEqZero (R := constants F) (by
    intro x
    by_cases hx : x = 0
    · exact Or.inr hx
    exact Or.inl (constants_unit hx))
  { (inferInstance : NormedCommRing (constants F)), (inferInstance : Field (constants F)) with
    norm_mul := by
      intro x y
      rw [← universal_norm, ← universal_norm x, ← universal_norm y]
      change ‖ev a_le_b le_rfl (x.val * y.val)‖ = _
      rw [map_mul, norm_product irrational_b]
    non_trivial := by
      refine ⟨⟨term (-1, 0) 1, keep_term (i := (-1, 0)) rfl _, fun i ↦ test_const i _⟩, ?_⟩
      change 1 < ‖(term (-1, 0) 1 : Base F)‖
      rw [norm_term _ one_ne_zero]
      simp [W, wt, Real.one_lt_exp_iff] }

abbrev K (F : Type) [Field F] := ↥(constants F)

instance complete : CompleteSpace (K F) := by
  have hc : Continuous (keep axis : Base F →+ Base F) := proj_cont _
  have hv : IsClosed (vertical F : Set (Base F)) := isClosed_eq hc continuous_id
  have hd : IsClosed {x : Base F | ∀ i, (tests F).d i x = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq ((tests F).dc i) continuous_const
  have : IsClosed (constants F : Set (Base F)) := hv.inter hd
  exact IsClosed.completeSpace_coe (s := (constants F : Set (Base F)))

/-- Global scalar action by horizontal sections. -/
def ρ (F : Type) [Field F] : K F →+* A F where
  toFun x := Graph.pure x.val x.property.2
  map_zero' := Graph.scalar_inj rfl
  map_one' := Graph.scalar_inj rfl
  map_add' x y := Graph.scalar_inj rfl
  map_mul' x y := Graph.scalar_inj (by rw [Graph.base_mul]; rfl)

theorem norm_ρ (x : K F) : ‖ρ F x‖ = ‖x‖ :=
  Graph.pure_norm _ x.property.2

theorem isometry_ρ (F : Type) [Field F] : Isometry (ρ F) :=
  AddMonoidHomClass.isometry_of_norm _ norm_ρ

/-- Every restricted scalar still has full norm in the empty coordinate. -/
theorem norm_piece (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (hl : l < b) (x : K F) :
    ‖fromGlobal ha h hb hl (ρ F x)‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · have h' := (compatible ha h hb hl).norm_le (res_le ha h hb) (whole F (ρ F x))
    exact h'.trans_eq (norm_ρ x)
  · have h' := Ambient.coeff_le (fromGlobal ha h hb hl (ρ F x)).val ∅
    rw [coeff_fromGlobal] at h'
    exact (norm_res ha h hb (⟨x.val, x.property.1⟩ : vertical F)).symm.trans_le h'

theorem isometry_piece (F : Type) [Field F] (ha : a ≤ l) (h : l ≤ r)
    (hb : r ≤ b) (hl : l < b) :
    Isometry ((fromGlobal ha h hb hl).comp (ρ F)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_piece ha h hb hl)

/-- Build the normed algebra using its concrete structure map. -/
abbrev algebra {B : Type} [NormedCommRing B] (f : K F →+* B) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    NormedAlgebra (K F) B :=
  { f.toAlgebra with
    norm_smul_le := fun x y ↦ by
      change ‖f x * y‖ ≤ ‖x‖ * ‖y‖
      exact (norm_mul_le (f x) y).trans_eq (by rw [hf]) }

abbrev globalAlgebra (F : Type) [Field F] : NormedAlgebra (K F) (A F) :=
  algebra (ρ F) norm_ρ

abbrev pieceAlgebra (F : Type) [Field F] (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (hl : l < b) :
    NormedAlgebra (K F) ↥(piece F h hl) :=
  algebra ((fromGlobal ha h hb hl).comp (ρ F)) (norm_piece ha h hb hl)

variable {u v : ℝ}

/-- Arbitrary restrictions commute with restriction from the global graph. -/
theorem comp_fromGlobal (ha : a ≤ l) (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r)
    (hb : r ≤ b) (h' : u < b) (x : A F) :
    restrict hu h hv h' (fromGlobal ha (hu.trans (h.trans hv)) hb (hu.trans_lt h') x) =
      fromGlobal (ha.trans hu) h (hv.trans hb) h' x := by
  apply Subtype.ext
  apply Ambient.ext
  intro J
  change res hu h hv (res ha (hu.trans (h.trans hv)) hb (atSet J x)) = _
  rw [res_res]
  rfl

/-- Restriction between two intervals as an algebra homomorphism over
the common nontrivially normed field. -/
def pieceMap (F : Type) [Field F] (ha : a ≤ l) (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r)
    (hb : r ≤ b) (h' : u < b) :
    letI := pieceAlgebra F ha (hu.trans (h.trans hv)) hb (hu.trans_lt h')
    letI := pieceAlgebra F (ha.trans hu) h (hv.trans hb) h'
    ↥(piece F (hu.trans (h.trans hv)) (hu.trans_lt h')) →ₐ[K F] ↥(piece F h h') :=
  letI := pieceAlgebra F ha (hu.trans (h.trans hv)) hb (hu.trans_lt h')
  letI := pieceAlgebra F (ha.trans hu) h (hv.trans hb) h'
  { restrict hu h hv h' with
    commutes' := fun x ↦ comp_fromGlobal ha hu h hv hb h' (ρ F x) }

end Scalars

open Scalars

variable (p : ℕ) [CharP F p] [NeZero p] [PerfectRing F p]

include p in
/-- Uniform norm bounds on lifts of the difference map, suitable for
coefficientwise lifting in any number of additional Tate variables. -/
theorem rational_bound (ha : a ≤ l) (hb : r ≤ b) (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ d : piece F (le_refl (q : ℝ)) (hr.trans_le hb), ∃ x z,
      restrict hl.le le_rfl le_rfl (hr.trans_le hb) x -
        restrict le_rfl le_rfl hr.le (hr.trans_le hb) z = d ∧
      ‖x‖ ≤ M * ‖d‖ ∧ ‖z‖ ≤ M * ‖d‖ := by
  have ht := hr.trans_le hb
  let := pieceAlgebra F ha hl.le ht.le (hl.trans ht)
  let := pieceAlgebra F (ha.trans hl.le) hr.le hb ht
  let := pieceAlgebra F (ha.trans hl.le) le_rfl ht.le ht
  obtain ⟨h₁, h₂⟩ := rational_endpoints (scalar_dense (F := F) p) ha hb q hl hr
  exact Patching.bounded_difference
    (pieceMap F ha hl.le le_rfl le_rfl ht.le ht)
    (pieceMap F (ha.trans hl.le) le_rfl le_rfl hr.le hb ht)
    (rational_cut p ha hb q hl hr) h₁ h₂

end ScottishThirty.Annulus
end
