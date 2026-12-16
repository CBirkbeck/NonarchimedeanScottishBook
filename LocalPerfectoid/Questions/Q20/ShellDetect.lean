module
public import LocalPerfectoid.Questions.Q20.ScaleContract
public import LocalPerfectoid.Questions.Q20.ShellGlobal

/-! # The sup norm from joint detection of power-boundedness -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z] {c : ℝ}

/-- Synchronized scales on a product with the maximum norm. -/
def Scale.prod (u : Scale A c) (v : Scale Z c) : Scale (A × Z) c where
  u := {
    val := (u.u,v.u)
    inv := (↑u.u⁻¹,↑v.u⁻¹)
    val_inv := Prod.ext u.u.mul_inv v.u.mul_inv
    inv_val := Prod.ext u.u.inv_mul v.u.inv_mul }
  small := max_le u.small v.small
  large := max_le u.large v.large

private theorem prod_pow_mul (hA : IsPowMul (‖·‖ : A → ℝ))
    (hZ : IsPowMul (‖·‖ : Z → ℝ)) : IsPowMul (‖·‖ : A × Z → ℝ) := by
  intro x n hn
  change max ‖x.1 ^ n‖ ‖x.2 ^ n‖ = (max ‖x.1‖ ‖x.2‖) ^ n
  rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  exact congrArg₂ max (hA _ hn) (hZ _ hn)

variable {E : ℕ → Type} [∀ i, NormedCommRing (E i)]

private def boxMap (a : ∀ i, A →+* E i) (h : ∀ i, ‖(1:E i)‖ ≤ 1)
    (ha : ∀ i x, ‖a i x‖ ≤ ‖x‖) : A →+* Box E h where
  toFun x := Box.ofFn h (fun i ↦ a i x) (fun i ↦ ha i x)
  map_zero' := by apply Box.ext; intro i; rw [Box.eval_ofFn,map_zero,map_zero]
  map_one' := by apply Box.ext; intro i; rw [Box.eval_ofFn,map_one,map_one]
  map_mul' x y := by
    apply Box.ext
    intro i
    rw [Box.eval_ofFn,map_mul,map_mul,Box.eval_ofFn,Box.eval_ofFn]
  map_add' x y := by
    apply Box.ext
    intro i
    rw [Box.eval_ofFn,map_add,map_add,Box.eval_ofFn,Box.eval_ofFn]

/-- To detect the norm it suffices to detect the closed unit ball.
All pieces use the same unit and the same normalization constant. -/
theorem detectsNorm_of_powerBounded (a : ∀ i, A →+* E i) (z : A →+* Z)
    (u : Scale A c) (v : ∀ i, Scale (E i) c) (w : Scale Z c)
    (hc : 0 < c) (hc' : c < 1)
    (hA : IsPowMul (‖·‖ : A → ℝ)) (hE : ∀ i, IsPowMul (‖·‖ : E i → ℝ))
    (hZ : IsPowMul (‖·‖ : Z → ℝ))
    (he : ∀ i, a i (u.u:A) = ((v i).u:E i)) (hw : z (u.u:A) = (w.u:Z))
    (ha : ∀ i, Continuous (a i)) (hz : Continuous z)
    (detect : ∀ x : A, IsPowerBounded (z x) → (∀ i, IsPowerBounded (a i x)) →
      IsPowerBounded x) : DetectsNorm a z := by
  let h := fun i ↦ Scale.norm_one_le (hE i)
  have ha' (i) := u.contract (v i) hc hc' hA (hE i) (a i) (he i) (ha i)
  have hz' := u.contract w hc hc' hA hZ z hw hz
  let t := (Box.scale h v).prod w
  let f := (boxMap a h ha').prod z
  have hf : f (u.u:A) = (t.u : Box E h × Z) := Prod.ext (Box.ext (fun i ↦ he i)) hw
  have hp := prod_pow_mul (Box.pmul h hE) hZ
  have hpb (x) (hx : IsPowerBounded (f x)) : IsPowerBounded x := by
    have h₁ := ((t.pseudo hc').isPowerBounded_iff_norm_le_one hp).mp hx
    exact detect _ (IsPowerBounded.of_norm_le_one ((norm_snd_le (f x)).trans h₁))
      (fun i ↦ IsPowerBounded.of_norm_le_one
        ((Box.eval_le (f x).1 i).trans ((norm_fst_le _).trans h₁)))
  intro x s
  refine ⟨fun hs ↦ ⟨(hz' _).trans hs,fun i ↦ (ha' i _).trans hs⟩,fun hs ↦ ?_⟩
  exact (u.inverse t hc hc' hA hp f hf hpb x).trans (max_le (Box.norm_le (x := (f x).1) hs.2) hs.1)

end ScottishTwenty.Shell
end
