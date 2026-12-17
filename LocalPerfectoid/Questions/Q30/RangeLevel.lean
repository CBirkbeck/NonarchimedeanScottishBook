module
public import LocalPerfectoid.Questions.Q30.RangeWeights

/-!
# The degree in the independent roots

A coefficient in disc degree n is killed by every string of n+1 root
derivatives. This formulation works directly on completed coefficients.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
variable {A : Type} [CommRing A]

def Low (d : ℕ → A →+ A) : ℕ → A → Prop
  | 0, x => x = 0
  | n + 1, x => ∀ i, Low d n (d i x)

theorem low_zero (d : ℕ → A →+ A) (n : ℕ) : Low d n 0 := by
  induction n with
  | zero => exact rfl
  | succ n ih => simp only [Low, map_zero, ih, implies_true]

variable {d : ℕ → A →+ A} {n m : ℕ} {x y : A}

theorem Low.add (hx : Low d n x) (hy : Low d n y) : Low d n (x + y) := by
  induction n generalizing x y with
  | zero => simp only [Low] at *
            rw [hx, hy, add_zero]
  | succ n ih =>
    rw [Low] at hx hy ⊢
    intro i
    rw [map_add]
    exact ih (hx i) (hy i)

theorem Low.neg (hx : Low d n x) : Low d n (-x) := by
  induction n generalizing x with
  | zero => simp only [Low] at *
            rw [hx, neg_zero]
  | succ n ih =>
    rw [Low] at hx ⊢
    intro i
    rw [map_neg]
    exact ih (hx i)

theorem Low.sum {ι : Type*} {f : ι → A} {s : Finset ι}
    (h : ∀ i ∈ s, Low d n (f i)) : Low d n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Low d n) (fun _ _ ↦ Low.add) (low_zero d n) h

theorem low_mul {n m : ℕ} {x y : A} (hd : ∀ i x y, d i (x * y) = x * d i y + y * d i x)
    (hx : Low d (n + 1) x) (hy : Low d (m + 1) y) :
    Low d (n + m + 1) (x * y) := by
  rw [Low]
  intro i
  rw [hd]
  apply Low.add
  · rw [Low] at hy
    cases m with
    | zero =>
      have h : d i y = 0 := hy i
      rw [h, mul_zero]
      exact low_zero _ _
    | succ m => exact low_mul hd hx (hy i)
  · rw [Low] at hx
    cases n with
    | zero =>
      have h : d i x = 0 := hx i
      rw [h, mul_zero]
      exact low_zero _ _
    | succ n =>
      rw [mul_comm, Nat.succ_add]
      exact low_mul hd (hx i) hy
termination_by n + m

theorem Low.op {D : A →+ A} (h : ∀ i x, d i (D x) = D (d i x))
    (hx : Low d n x) : Low d n (D x) := by
  induction n generalizing x with
  | zero => simp only [Low] at *
            rw [hx, map_zero]
  | succ n ih =>
    rw [Low] at hx ⊢
    intro i
    rw [h]
    exact ih (hx i)

theorem low_map {B : Type} [CommRing B] {e : ℕ → B →+ B} (f : A →+* B)
    (hf : Function.Injective f) (h : ∀ i x, e i (f x) = f (d i x)) (n : ℕ) (x : A) :
    Low e n (f x) ↔ Low d n x := by
  induction n generalizing x with
  | zero => exact map_eq_zero_iff f hf
  | succ n ih => simp only [Low, h, ih]

theorem closed_low [TopologicalSpace A] [T2Space A]
    (hc : ∀ i, Continuous (d i)) (n : ℕ) : IsClosed {x | Low d n x} := by
  induction n with
  | zero => exact isClosed_singleton (X := A) (x := 0)
  | succ n ih =>
    simp only [Low, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ ih.preimage (hc i)

end ScottishThirty.Deformation.Range
end
