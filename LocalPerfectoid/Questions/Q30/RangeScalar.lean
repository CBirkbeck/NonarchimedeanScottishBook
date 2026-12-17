module

public import LocalPerfectoid.Questions.Q30.RangeTate
public import LocalPerfectoid.Questions.Q30.ScalarField

/-!
# Common coefficients for all uniform charts

The common field used for the original graph is embedded by squaring
the residue coefficients while fixing both Laurent variables. This
retains the valuation, and both kinds of derivations kill the image.
No compatibility of the old and new derivative tables is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc UniformSpace

variable {F : Type} [Field F] [CharP F 2] {l r u v : ℝ}

def squarePoly : Poly (Residue F) l r →+* Poly (Residue F) l r :=
  AddMonoidAlgebra.mapRingHom Exp (frobenius (Residue F) 2)

theorem coeff_squarePoly (x : Poly (Residue F) l r) (i : Exp) :
    cf (squarePoly x) i = cf x i ^ 2 :=
  AddMonoidAlgebra.coeff_mapRingHom (frobenius (Residue F) 2) x i

theorem norm_squarePoly (x : Poly (Residue F) l r) : ‖squarePoly x‖ = ‖x‖ := by
  apply le_antisymm
  · apply size_le (nonneg x)
    intro i hi
    rw [coeff_squarePoly] at hi
    exact term_le _ _ (fun h ↦ hi (by rw [h, zero_pow (by decide : 2 ≠ 0)]))
  · apply size_le (nonneg (squarePoly x))
    intro i hi
    exact term_le _ _ (by rw [coeff_squarePoly]; exact pow_ne_zero _ hi)

theorem cont_squarePoly : Continuous (squarePoly (F := F) (l := l) (r := r)) :=
  (AddMonoidHomClass.isometry_of_norm _ norm_squarePoly).continuous

def squareCoeff : SectionRing F l r →+* SectionRing F l r :=
  Completion.mapRingHom squarePoly cont_squarePoly

theorem squareCoeff_coe (x : Poly (Residue F) l r) :
    squareCoeff (↑x : SectionRing F l r) = ↑(squarePoly x) :=
  Completion.mapRingHom_coe _ _

theorem squareCoeff_cont :
    Continuous (squareCoeff (F := F) (l := l) (r := r)) :=
  Completion.continuous_map

theorem norm_squareCoeff (x : SectionRing F l r) : ‖squareCoeff x‖ = ‖x‖ := by
  refine Completion.induction_on x (isClosed_eq squareCoeff_cont.norm continuous_norm) ?_
  intro y
  rw [squareCoeff_coe, Completion.norm_coe, Completion.norm_coe, norm_squarePoly]

theorem squareCoeff_term (i : Exp) (z : Residue F) :
    squareCoeff (term i z : SectionRing F l r) = term i (z ^ 2) := by
  unfold term
  rw [squareCoeff_coe]
  exact congrArg (fun y : Poly (Residue F) l r ↦ (↑y : SectionRing F l r))
    (AddMonoidAlgebra.mapRingHom_single (frobenius (Residue F) 2) i z)

theorem res_squareCoeff (hl : l ≤ u) (h : u ≤ v) (hr : v ≤ r)
    (x : SectionRing F l r) :
    Annulus.res hl h hr (squareCoeff x) = squareCoeff (Annulus.res hl h hr x) := by
  refine Completion.induction_on x (isClosed_eq ((res_cont hl h hr).comp squareCoeff_cont)
    (squareCoeff_cont.comp (res_cont hl h hr))) ?_
  intro y
  rw [squareCoeff_coe, res_coe, res_coe, squareCoeff_coe]
  rfl

theorem square_term_mem (i : Exp) (z : Residue F) :
    C (term i (z ^ 2)) ∈ chart F l r := by
  rw [term_const, map_mul]
  apply Subring.mul_mem _ (monomial l r i).property
  intro t hl hr
  have : Nontrivial (Fibre F t) := NormOneClass.nontrivial
  let : CharP (Fibre F t) 2 :=
    charP_of_injective_ringHom (c (k := Residue F) t t).injective 2
  have hv (j n : ℕ) :
      rootOp t j (atRadius hl hr (C (c l r (z ^ 2))) n) = 0 := by
    rw [atRadius, entry_C]
    split
    · rw [ev_c, map_pow, sq, rootOp_rule, CharTwo.add_self_eq_zero]
    simp
  constructor
  · intro n
    rw [Low]
    intro j
    rw [hv]
    exact low_zero _ _
  intro j hj
  refine ⟨hv _ _, fun n ↦ ?_⟩
  rw [hv, atRadius, entry_C]
  split
  · rw [ev_c, map_pow, sq, δ_rule, CharTwo.add_self_eq_zero, mul_zero]
  simp

theorem squareCoeff_mem (x : SectionRing F l r) : C (squareCoeff x) ∈ chart F l r := by
  have hc : Continuous (C (R := SectionRing F l r)) :=
    (AddMonoidHomClass.isometry_of_norm _ norm_C).continuous
  refine Completion.induction_on x ((chart_closed F l r).preimage
    (hc.comp squareCoeff_cont)) ?_
  intro y
  change C (squareCoeff (↑y : SectionRing F l r)) ∈ chart F l r
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz =>
    rw [Completion.coe_add, map_add, map_add]
    exact Subring.add_mem _ hy hz
  | hm i z =>
    change C (squareCoeff (term i z)) ∈ chart F l r
    rw [squareCoeff_term]
    exact square_term_mem _ _

def scalarMap (F : Type) [Field F] [CharP F 2] (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) :
    Scalars.K F →+* Piece F l r :=
  (C.comp (squareCoeff.comp ((Annulus.res ha h hb).comp
    (Scalars.constants F).subtype))).codRestrict _ (fun _ ↦ squareCoeff_mem _)

theorem norm_scalarMap (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (x : Scalars.K F) :
    ‖scalarMap F ha h hb x‖ = ‖x‖ := by
  change ‖C (squareCoeff (Annulus.res ha h hb x.val))‖ = ‖x‖
  rw [norm_C, norm_squareCoeff]
  exact Scalars.norm_res ha h hb (⟨x.val, x.property.1⟩ : Scalars.vertical F)

abbrev scalarAlg (F : Type) [Field F] [CharP F 2] (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) :
    NormedAlgebra (Scalars.K F) (Piece F l r) :=
  Scalars.algebra (scalarMap F ha h hb) (norm_scalarMap ha h hb)

theorem restrict_scalar (ha : a ≤ l) (hl : l ≤ u) (h : u ≤ v) (hr : v ≤ r)
    (hb : r ≤ b) (x : Scalars.K F) :
    restrict hl h hr (scalarMap F ha (hl.trans (h.trans hr)) hb x) =
      scalarMap F (ha.trans hl) h (hr.trans hb) x := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  rw [restrict_entry]
  change Annulus.res hl h hr (entry n (C (squareCoeff
    (Annulus.res ha (hl.trans (h.trans hr)) hb x.val)))) =
    entry n (C (squareCoeff (Annulus.res (ha.trans hl) h (hr.trans hb) x.val)))
  rw [entry_C, entry_C]
  split
  · rw [res_squareCoeff, res_res]
  exact map_zero _

def restrictAlg (F : Type) [Field F] [CharP F 2] (ha : a ≤ l) (hl : l ≤ u)
    (h : u ≤ v) (hr : v ≤ r) (hb : r ≤ b) :
    letI := scalarAlg F ha (hl.trans (h.trans hr)) hb
    letI := scalarAlg F (ha.trans hl) h (hr.trans hb)
    Piece F l r →ₐ[Scalars.K F] Piece F u v :=
  letI := scalarAlg F ha (hl.trans (h.trans hr)) hb
  letI := scalarAlg F (ha.trans hl) h (hr.trans hb)
  { restrict hl h hr with commutes' := restrict_scalar ha hl h hr hb }

end ScottishThirty.Deformation.Range
end
