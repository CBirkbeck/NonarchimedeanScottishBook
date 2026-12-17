module
public import LocalPerfectoid.Questions.Q30.AmbientCut
public import LocalPerfectoid.Questions.Q30.UniformExample

/-!
# Dimension two for the ordinary and horizontal annulus with a disc variable

A nonzero equation determines one rational cut. Its left quotient has dimension
at most one by the special fibre calculation. On the right Weierstrass division
makes the quotient finite over the ordinary Laurent annulus. The dimension test
then descends through the cut.
-/
@[expose] public section
noncomputable section
namespace ScottishThirty
namespace AmbientBound
open Annulus Radii Patching Restricted TauCeti.Huber

variable {k F : Type} [Field k] [Field F]

theorem drop {S : Type} [CommRing S] [IsDomain S] (h : ringKrullDim S ≤ 2)
    (g : S) (hg : g ≠ 0) : ringKrullDim (S ⧸ Ideal.span {g}) ≤ 1 := by
  have hh := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hg)).trans h
  have h' : ringKrullDim (S ⧸ Ideal.span {g}) < 2 := by
    by_contra! he
    exact (show ¬(2 : WithBot ℕ∞) + 1 ≤ 2 by norm_num) ((add_le_add_left he _).trans hh)
  exact Order.le_of_lt_succ h'

theorem left_bound (q : ℚ) (hl : a < q) (hr : (q : ℝ) < b)
    (g : Series 1 (R k a b)) (hg : g ≠ 0) :
    IsNoetherianRing (Gauss 1 (R k a q) ⧸ Ideal.span {side le_rfl hl.le hr.le g}) ∧
    ringKrullDim (Gauss 1 (R k a q) ⧸ Ideal.span {side le_rfl hl.le hr.le g}) ≤ 1 := by
  have hn : side le_rfl hl.le hr.le g ≠ 0 := by
    intro he
    apply hg
    apply Restricted.ext
    intro i
    apply res_inj le_rfl hl.le hr.le
    have e := congrArg (entry · i) (gaussEquiv.injective (he.trans (map_zero gaussEquiv).symm))
    exact (entry_map _ _ _ _).symm.trans (e.trans (by
      simp only [entry, Subring.coe_zero, map_zero]))
  have h : (1 : ℚ) ≤ q := Rat.cast_le (K := ℝ) |>.mp (by simpa [a] using hl.le)
  have hd : ringKrullDim (Gauss 1 (R k a q)) ≤ 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv gaussEquiv]
    rw [show a = ((1 : ℚ) : ℝ) by simp [a]]
    exact rational_dimension k 1 q h
  have hs : IsStronglyNoetherian (R k a q) := by
    rw [show a = ((1 : ℚ) : ℝ) by simp [a]]
    exact strongly_noetherian_ordinary k 1 q h
  have : IsNoetherianRing (Gauss 1 (R k a q)) :=
    isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv
  have := ordinary_domain k hl.le
  exact ⟨inferInstance, drop hd _ hn⟩

theorem principal (g : Deformation.ambient F) (hg : g ≠ 0) :
    IsNoetherianRing (Deformation.ambient F ⧸ Ideal.span {g}) ∧ ∀ x y, test g x y := by
  obtain ⟨q, hl, hr, hn, hd⟩ := outer_quotient g hg
  obtain ⟨hL, dL⟩ := left_bound q hl hr g hg
  have e := Ideal.quotientEquiv (Ideal.span {outerMap hl.le hr.le g})
    (Ideal.span {side hl.le hr.le le_rfl g}) gaussEquiv
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  exact glue_sides q hl hr g hL (isNoetherianRing_of_ringEquiv _ e) dL
    ((ringKrullDim_eq_of_ringEquiv e).symm.trans_le hd)

theorem upper (F : Type) [Field F] : ringKrullDim (Deformation.ambient F) ≤ 2 := by
  have := ordinary_domain (Residue F) a_le_b
  exact dimension_of_test fun g hg ↦ (principal g hg).2

theorem lower (F : Type) [Field F] : 2 ≤ ringKrullDim (Deformation.ambient F) := by
  have := ordinary_domain (Residue F) a_le_b
  have hd : 1 ≤ ringKrullDim (Base F) := by
    by_contra! hh
    have h' : ringKrullDim (Base F) ≤ 0 := Order.le_of_lt_succ hh
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h'
    obtain ⟨hn, hu⟩ := innerEquation_test (F := F)
    exact hu (isUnit_iff_exists_inv.mpr (Ring.KrullDimLE.isField_of_isDomain.mul_inv_cancel hn))
  let f : Deformation.ambient F →+* Base F :=
    { Disc.entry 0 with
      map_one' := by
        change Disc.entry 0 (1 : Deformation.ambient F) = 1
        rw [← map_one Disc.C, Disc.entry_C, ite_eq_left rfl]
      map_mul' := Disc.entry_zero_mul }
  have hs : Function.Surjective f := fun x ↦ ⟨Disc.C x, by
    change Disc.entry 0 (Disc.C x) = x
    simp⟩
  have hx : (Disc.X : Deformation.ambient F) ≠ 0 :=
    fun he ↦ by simpa [he] using (Disc.norm_X (R := Base F))
  have hl := ringKrullDim_succ_le_of_surjective f hs (mem_nonZeroDivisors_of_ne_zero hx)
    (by change Disc.entry 0 Disc.X = (0 : Base F); simp)
  exact le_trans (by norm_num : (2 : WithBot ℕ∞) ≤ 1 + 1) ((add_le_add_left hd _).trans hl)

end AmbientBound

namespace Deformation
variable {F : Type} [Field F]

theorem dimension (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1) [CharP F 2] :
    ringKrullDim (Ring w hw) = 2 := by
  exact le_antisymm ((ringKrullDim_eq w hw).trans_le (AmbientBound.upper F))
    (two_le_ringKrullDim w hw)

theorem ambient_dimension (F : Type) [Field F] :
    ringKrullDim (ambient F) = 2 :=
  (AmbientBound.upper F).antisymm (AmbientBound.lower F)

theorem ambient_noetherian (F : Type) [Field F] : IsNoetherianRing (ambient F) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases h : I = ⊥
  · rw [h]; exact Submodule.fg_bot
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact (Patching.noetherian_quotient_iff g).mp (AmbientBound.principal g hg').1 I hg

theorem uniform_dimension : ringKrullDim B = 2 := dimension family bounds

end Deformation
end ScottishThirty
end
