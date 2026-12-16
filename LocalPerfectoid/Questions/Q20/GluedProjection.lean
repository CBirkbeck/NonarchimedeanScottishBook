module
public import LocalPerfectoid.Questions.Q20.ShellFixed
public import LocalPerfectoid.Questions.Q20.BoundaryPullback

/-! # Coordinates of the bounded shell pullback -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.glued
open Function Filter Topology

set_option maxHeartbeats 1600000

variable {W : Type} [NormedCommRing W]
    {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    {h : ∀ i, ‖(1:H i)‖ ≤ 1} (l : ∀ i, H i →+* J i) (r : ∀ i, H (i+1) →+* J i)
    (θ : W →+* Corona H h)

local notation "P" => (glued l r θ)

def shellMap (i : ℕ) : P →+* H i where
  toFun x := Box.eval i x.val.1
  map_zero' := map_zero (Box.eval i)
  map_one' := map_one (Box.eval i)
  map_mul' x y := map_mul (Box.eval i) x.val.1 y.val.1
  map_add' x y := map_add (Box.eval i) x.val.1 y.val.1

def closedMap : P →+* W where
  toFun x := x.val.2
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem detects : DetectsNorm (shellMap l r θ) (closedMap l r θ) := by
  intro x s
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ s ↔ ‖x.val.2‖ ≤ s ∧ ∀ i, ‖Box.eval i x.val.1‖ ≤ s
  rw [max_le_iff,and_comm]
  exact and_congr_right' ⟨fun hs i ↦ (Box.eval_le _ i).trans hs,Box.norm_le⟩

theorem vanishing (x : P) (hx : closedMap l r θ x = 0) :
    Tendsto (fun i ↦ ‖shellMap l r θ i x‖) atTop (𝓝 0) := by
  apply (Corona.red_zero (x := x.val.1)).mp
  exact x.property.2.trans ((congrArg θ hx).trans (map_zero θ))

/-- Pair a bounded shell map with its prescribed boundary. -/
def pair {B : Type} [CommRing B] (f : B →+* Box H h) (g : B →+* W)
    (hf : ∀ x i, l i (Box.eval i (f x)) = r i (Box.eval (i+1) (f x)))
    (hg : ∀ x, Corona.red (f x) = θ (g x)) : B →+* P :=
  (f.prod g).codRestrict (glued l r θ) (fun x ↦ ⟨hf x,hg x⟩)

end ScottishTwenty.Shell.glued
end
