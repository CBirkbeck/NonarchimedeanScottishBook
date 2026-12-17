module

public import LocalPerfectoid.Questions.Q30.RangeCut
public import LocalPerfectoid.Questions.Q30.OrdinaryDimension

/-!
# Uniformity and endpoint norms on the horizontal pieces
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Disc TauCeti TauCeti.Huber
variable {F : Type} [Field F] {l r t : ℝ}

def monomial (l r : ℝ) (e : Exp) : Piece F l r :=
  ⟨C (term e 1), fun _ hl hr ↦ test_mono hl hr e⟩

theorem small (F : Type) [Field F] (l r : ℝ) :
    ‖monomial (F := F) l r (1, 0)‖ < 1 := by
  change ‖C (term (1, 0) 1 : SectionRing F l r)‖ < 1
  rw [norm_C]
  exact pi_small _ _ _

theorem pseudo (F : Type) [Field F] (l r : ℝ) :
    IsPseudoUniformizer (monomial (F := F) l r (1, 0)) := by
  refine IsPseudoUniformizer.of_norm_lt_one ?_ (small F l r)
  apply IsUnit.of_mul_eq_one (monomial l r (-(1, 0)))
  apply Subtype.ext
  change C (term (1, 0) 1) * C (term (-(1, 0)) 1) = (1 : Raw F l r)
  rw [← map_mul, term_mul, add_neg_cancel, mul_one, term_one, map_one]

instance : IsTateRing (Piece F l r) :=
  IsTateRing.of_isUnit_norm_lt_one (pseudo F l r).isUnit (small F l r)

theorem uniform (F : Type) [Field F] (h : l ≤ r) : IsUniform (Piece F l r) := by
  apply IsUniform.of_isPowMul (pseudo F l r)
  intro x n hn
  exact Disc.isPowMul (norm_pow_mul (Residue F) h) x.val hn

theorem domain (F : Type) [Field F] (h : l ≤ r) : IsDomain (Piece F l r) := by
  let := ordinary_domain (Residue F) h
  let := Disc.domain (R := SectionRing F l r)
  infer_instance

theorem endpoints (h : l ≤ r) (x : Piece F l r) :
    ‖x‖ = max ‖restrict le_rfl le_rfl h x‖ ‖restrict h le_rfl le_rfl x‖ := by
  refine le_antisymm ?_ (max_le (restrict_le ..) (restrict_le ..))
  change ‖x.val‖ ≤ _
  apply Disc.norm_le
  intro n
  rw [Annulus.endpoints h]
  exact max_le_max (entry_bound n (restrict le_rfl le_rfl h x).val)
    (entry_bound n (restrict h le_rfl le_rfl x).val)

theorem fibre_mul (x y : Piece F t t) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  let : NormMulClass (Fibre F t) := ⟨Annulus.norm_product_all⟩
  change ‖Patching.Restricted.gaussEquiv (x.val * y.val)‖ =
    ‖Patching.Restricted.gaussEquiv x.val‖ * ‖Patching.Restricted.gaussEquiv y.val‖
  rw [map_mul, norm_mul]

end ScottishThirty.Deformation.Range
end
