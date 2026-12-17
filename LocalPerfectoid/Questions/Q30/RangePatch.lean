module

public import LocalPerfectoid.Questions.Q30.RangeScalar
public import LocalPerfectoid.Questions.Q30.RangeEndpoint

/-!
# Patching principal quotients of the uniform graph

Density and the additive difference problem are scalar problems. Only
the side quotients and overlap require noetherianity. In particular,
flatness over a possibly nonnoetherian side ring is not an input.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Patching
variable {F : Type} [Field F] {l r t : ℝ}

def Difference (F : Type) [Field F] (hl : l ≤ t) (hr : t ≤ r) : Prop :=
  ∀ z : Piece F t t, ∃ (x : Piece F l t) (y : Piece F t r),
    restrict hl le_rfl le_rfl x - restrict le_rfl le_rfl hr y = z

theorem cut (hl : l ≤ t) (hr : t ≤ r) (hd : Difference F hl hr) :
    Cut (restrict (F := F) le_rfl hl hr) (restrict hl hr le_rfl)
      (restrict hl le_rfl le_rfl) (restrict le_rfl le_rfl hr) where
  comm x := by rw [restrict_twice, restrict_twice]
  sep _ _ hx _ := restrict_inj le_rfl hl hr hx
  glue := glue hl hr
  diff := hd

theorem patch [CharP F 2] (n : ℕ) (ha : a ≤ l) (hb : r ≤ b)
    (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r)
    (hL : DenseRange (restrict (F := F) hl.le le_rfl le_rfl))
    (hR : DenseRange (restrict (F := F) le_rfl le_rfl hr.le))
    (hd : Difference F hl.le hr.le)
    [IsNoetherianRing (WithVars F q q n)] (g : WithVars F l r n)
    (h₁ : IsNoetherianRing (WithVars F l q n ⧸ Ideal.span {shrink n le_rfl hl.le hr.le g}))
    (h₂ : IsNoetherianRing (WithVars F q r n ⧸ Ideal.span {shrink n hl.le hr.le le_rfl g})) :
    IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {g}) := by
  let := scalarAlg F ha hl.le (hr.le.trans hb)
  let := scalarAlg F (ha.trans hl.le) hr.le hb
  let := scalarAlg F (ha.trans hl.le) le_rfl (hr.le.trans hb)
  obtain ⟨hp, hpn⟩ := left_endpoint n q hl hL
  obtain ⟨hq, hqn⟩ := right_endpoint n q hr hR
  exact Restricted.noetherian_modulo_gauss_cut n
    (restrictAlg F ha hl.le le_rfl le_rfl (hr.le.trans hb))
    (restrictAlg F (ha.trans hl.le) le_rfl le_rfl hr.le hb)
    (cut hl.le hr.le hd) (restrict_cont ..) (restrict_cont ..)
    (isometry hl.le hr.le) hp hq hpn hqn g h₁ h₂

end ScottishThirty.Deformation.Range
end
