module
public import LocalPerfectoid.Questions.Q30.AmbientOuter
public import LocalPerfectoid.Questions.Q30.AmbientRational

/-! # Descent of the dimension test through a single rational cut -/
@[expose] public section
noncomputable section
namespace ScottishThirty.AmbientBound
open Annulus Radii Patching Restricted TauCeti.Huber

variable {F k : Type} [Field F] [Field k] {l t r : ℝ}

abbrev chart (h : l ≤ t) (h' : t ≤ r) :
    Gauss 1 (R k l r) →+* Gauss 1 (R k t t) :=
  gaussMap 1 (ev (k := k) h h') (ev_cont _ _)

theorem chart_endpoint (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    Endpoint (chart (k := k) hl.le le_rfl) ∧ Endpoint (chart (k := k) le_rfl hr.le) := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  constructor
  · obtain ⟨hpos, hlt, hone, hdecay⟩ := left_decay (k := k) hl _ _ q.den_pos he
    let i : Exp := (q.num, q.den)
    exact gauss_endpoint 1 (ev_cont _ _) (res_dense hl.le le_rfl le_rfl) (ev_le _ _)
      (term i 1) (term (-i) 1) (by rw [term_mul, neg_add_cancel, one_mul, term_one])
      hone.le _ hpos.le hlt hdecay
  · obtain ⟨hpos, hlt, hone, hdecay⟩ := right_decay (k := k) hr _ _ q.den_pos he
    let i : Exp := -(q.num, (q.den : ℤ))
    exact gauss_endpoint 1 (ev_cont _ _) (res_dense le_rfl le_rfl hr.le) (ev_le _ _)
      (term i 1) (term (-i) 1) (by rw [term_mul, neg_add_cancel, one_mul, term_one])
      hone.le _ hpos.le hlt hdecay

def side {u v : ℝ} (h : l ≤ u) (h' : u ≤ v) (h'' : v ≤ r) :
    Series 1 (R k l r) →+* Gauss 1 (R k u v) :=
  gaussEquiv.toRingHom.comp
    (Restricted.map 1 (Annulus.res (k := k) h h' h'') (res_cont _ _ _))

theorem disc_cut (hl : l ≤ t) (hr : t ≤ r) :
    @Cut (Series 1 (R k l r)) (Gauss 1 (R k l t)) (Gauss 1 (R k t r))
      (Gauss 1 (R k t t)) _ _ _ _
      (side (l := l) (u := l) (v := t) (r := r) (k := k) le_rfl hl hr)
      (side (l := l) (u := t) (v := r) (r := r) (k := k) hl hr le_rfl)
      (chart (k := k) (l := l) (r := t) (t := t) hl le_rfl)
      (chart (k := k) (l := t) (r := r) (t := t) le_rfl hr) := by
  have hi : Isometry (fun x : R k l r ↦
      (Annulus.res le_rfl hl hr x, Annulus.res hl hr le_rfl x)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
    change max ‖Annulus.res le_rfl hl hr x - Annulus.res le_rfl hl hr y‖
      ‖Annulus.res hl hr le_rfl x - Annulus.res hl hr le_rfl y‖ = _
    rw [← map_sub, ← map_sub, norm_cut hl hr (x - y)]
  obtain ⟨L, U, hL, hU, he⟩ := split_difference (k := k) hl hr
  have H := (cut (k := k) hl hr).restricted 1 (res_cont ..) (res_cont ..)
    (ev_cont ..) (ev_cont ..) hi (M := 1)
    (fun d ↦ ⟨L d, U d, he d, by rw [one_mul]; exact hL _, by rw [one_mul]; exact hU _⟩)
  refine H.congr (.refl _) gaussEquiv gaussEquiv gaussEquiv ?_ ?_ ?_ ?_
  · intro x; rfl
  · intro x; rfl
  · exact gaussMap_apply _ _
  · exact gaussMap_apply _ _

open Scalars

abbrev scalarAlg (F : Type) [Field F] (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) :
    NormedAlgebra (K F) (R (Residue F) l r) :=
  algebra ((Annulus.res ha h hb).comp (constants F).subtype)
    (fun x ↦ norm_res ha h hb (⟨x.val, x.property.1⟩ : vertical F))

def evAlg (F : Type) [Field F] (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b) :
    letI := scalarAlg F ha (hl.trans hr) hb
    letI := scalarAlg F (ha.trans hl) le_rfl (hr.trans hb)
    R (Residue F) l r →ₐ[K F] R (Residue F) t t :=
  letI := scalarAlg F ha (hl.trans hr) hb
  letI := scalarAlg F (ha.trans hl) le_rfl (hr.trans hb)
  { ev hl hr with commutes' := fun x ↦ ev_res ha (hl.trans hr) hb hl hr x.val }

theorem glue_sides (q : ℚ) (hl : a < q) (hr : (q : ℝ) < b)
    (g : Series 1 (Base F))
    (hL : IsNoetherianRing (Gauss 1 (R (Residue F) a q) ⧸ Ideal.span {side le_rfl hl.le hr.le g}))
    (hR : IsNoetherianRing (Gauss 1 (R (Residue F) q b) ⧸ Ideal.span {side hl.le hr.le le_rfl g}))
    (dL : ringKrullDim (Gauss 1 (R (Residue F) a q) ⧸ Ideal.span {side le_rfl hl.le hr.le g}) ≤ 1)
    (dR : ringKrullDim (Gauss 1 (R (Residue F) q b) ⧸ Ideal.span {side hl.le hr.le le_rfl g}) ≤ 1) :
    IsNoetherianRing (Series 1 (Base F) ⧸ Ideal.span {g}) ∧ ∀ x y, test g x y := by
  let := scalarAlg F le_rfl hl.le hr.le
  let := scalarAlg F hl.le hr.le le_rfl
  let := scalarAlg F hl.le le_rfl hr.le
  have := IsTateRing.of_normedAlgebra (K F) (Gauss 1 (R (Residue F) a q))
  have := IsTateRing.of_normedAlgebra (K F) (Gauss 1 (R (Residue F) q b))
  have := strongly_noetherian_ordinary (Residue F) q q le_rfl
  have : IsNoetherianRing (Gauss 1 (R (Residue F) q q)) :=
    isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv
  obtain ⟨p, p'⟩ := chart_endpoint (k := Residue F) q hl hr
  refine ⟨noetherian_modulo_cut
    (gaussAlgMap 1 (evAlg F le_rfl hl.le le_rfl hr.le) (ev_cont hl.le le_rfl))
    (gaussAlgMap 1 (evAlg F hl.le le_rfl hr.le le_rfl) (ev_cont le_rfl hr.le))
    (disc_cut hl.le hr.le) p p' g hL hR, ?_⟩
  intro x y
  exact glue_test
    (gaussAlgMap 1 (evAlg F le_rfl hl.le le_rfl hr.le) (ev_cont hl.le le_rfl))
    (gaussAlgMap 1 (evAlg F hl.le le_rfl hr.le le_rfl) (ev_cont le_rfl hr.le))
    (disc_cut hl.le hr.le) p p' g x y hL hR (test_of_quotient _ _ _ dL)
    (test_of_quotient _ _ _ dR)

end ScottishThirty.AmbientBound
end
