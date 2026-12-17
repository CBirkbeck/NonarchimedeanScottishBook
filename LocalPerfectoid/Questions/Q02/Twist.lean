module

public import LocalPerfectoid.Questions.Q02.DeepRoots
public import LocalPerfectoid.Questions.Q02.SignedChange

/-!
# The coordinate substitution directly in the untilt

Given a unit tower w and a small coefficient tower b on the preceding
variables, construct a compatible tower W by correcting 1 - b/w^p.
Only b at level one is prescribed by the monomial to be lifted.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry

open Filter Topology IsUltrametricDist LocalPerfectoid.Mixed
variable {D : Type*} [NormedCommRing D] [NormOneClass D] [IsUltrametricDist D]
  [NormMulClass D] {p : ℕ}

omit [IsUltrametricDist D] in
theorem unit_inv_norm {u : Dˣ} (h : ‖(u : D)‖ = 1) : ‖(↑u⁻¹ : D)‖ = 1 := by
  have h' := congrArg norm u.mul_inv
  rwa [norm_mul, h, one_mul, norm_one] at h'

def correction (p : ℕ) (w : ℕ → Dˣ) (b : ℕ → D) (n : ℕ) : D :=
  b n * (↑(w n)⁻¹ : D) ^ p

omit [IsUltrametricDist D] in
theorem correction_norm (p : ℕ) {w : ℕ → Dˣ} (hw : ∀ n, ‖(w n : D)‖ = 1)
    (b : ℕ → D) (n : ℕ) : ‖correction p w b n‖ = ‖b n‖ := by
  rw [correction, norm_mul, norm_pow, unit_inv_norm (hw n), one_pow, mul_one]

omit [IsUltrametricDist D] [NormOneClass D] [NormMulClass D] in
theorem correction_pow {w : ℕ → Dˣ} (hw : ∀ n, w (n + 1) ^ p = w n)
    {b : ℕ → D} (hb : ∀ n, b (n + 1) ^ p = b n) (n : ℕ) :
    correction p w b (n + 1) ^ p = correction p w b n := by
  rw [correction, correction, mul_pow, hb, ← Units.val_pow_eq_pow_val, inv_pow, hw]

/-- The two systems of torus units and the coefficient tower. -/
structure Twist (p : ℕ) (D : Type*) [NormedCommRing D] where
  w : ℕ → Dˣ
  b : ℕ → D
  W : ℕ → Dˣ
  wn : ∀ n, ‖(w n : D)‖ = 1
  bn : ∀ n, ‖b n‖ < 1
  Wn : ∀ n, ‖(W n : D)‖ = 1
  wp : ∀ n, w (n + 1) ^ p = w n
  bp : ∀ n, b (n + 1) ^ p = b n
  Wp : ∀ n, W (n + 1) ^ p = W n
  lim : ∀ n, Tendsto (fun m ↦ (w n : D) *
    approx p (fun _ ↦ 1) (correction p w b) n m) atTop (𝓝 (W n : D))
  err : ∀ n, ‖(W n : D) * (↑(w n)⁻¹ : D) - (1 - correction p w b n)‖ ≤ ‖(p : D)‖

theorem exists_twist [CompleteSpace D] (hp : p.Prime) (hs : ‖(p : D)‖ < 1)
    (w : ℕ → Dˣ) (b : ℕ → D) (hw : ∀ n, ‖(w n : D)‖ = 1)
    (hb : ∀ n, ‖b n‖ < 1) (hwp : ∀ n, w (n + 1) ^ p = w n)
    (hbp : ∀ n, b (n + 1) ^ p = b n) :
    ∃ T : Twist p D, T.w = w ∧ T.b = b := by
  let a := correction p w b
  have ha (n : ℕ) : ‖a n‖ < 1 := (correction_norm p hw b n).trans_lt (hb n)
  obtain ⟨q, ht, hq, -, -, he⟩ := corrected_difference hp hs (x := fun _ ↦ (1 : D)) (y := a)
    (fun _ ↦ norm_one.le) (fun n ↦ (ha n).le) (fun _ ↦ one_pow _) (correction_pow hwp hbp)
  have hc (n : ℕ) : ‖q n - 1‖ < ‖(1 : D)‖ := by
    rw [norm_one]
    apply lt_of_le_of_lt _ (max_lt hs (ha n))
    apply triangle (y := 1 - a n) ((he n).trans (le_max_left _ _))
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact le_max_right _ _
  choose u hu _ hnu _ using fun n ↦ close_unit isUnit_one (hc n)
  have eu (n : ℕ) : (u n : D) = q n := by simpa using (hu n).symm
  refine ⟨⟨w, b, fun n ↦ w n * u n, hw, hb, ?_, hwp, hbp, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro n
    rw [Units.val_mul, norm_mul, hw, hnu, one_mul]
  · intro n
    rw [mul_pow, hwp]
    congr 1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, eu, eu, hq]
  · intro n
    rw [Units.val_mul, eu]
    exact (ht n).const_mul _
  · intro n
    rw [Units.val_mul, eu, mul_right_comm, Units.mul_inv, one_mul]
    exact he n

namespace Twist
variable (T : Twist p D)

/-- First roots on the two original charts now give the precise input
to the signed obstruction. -/
def change {B C : Type*} [NormedCommRing B] [NormedCommRing C]
    {f : B →+* D} {g : C →+* D} {δ : ℝ} {z : D}
    (w : B) (W : C) (hw : ‖w‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hef : f w = T.w 1) (heg : g W = T.W 1)
    (hb : T.b 1 = (p : D) * z) (hz : ‖z‖ = 1) (hδ : ‖T.b 2‖ ≤ δ) :
    Change p δ f g z where
  w := w
  W := W
  a := correction p T.w T.b
  hw := hw
  hW := hW
  hwD := by rw [hef, T.wn]
  ha n := (correction_norm p T.wn _ _).trans_le (T.bn n).le
  hpow := correction_pow T.wp T.bp
  ha₁ := by rw [correction_norm p T.wn, hb, norm_mul, hz, mul_one]
  ha₂ := (correction_norm p T.wn _ _).trans_le hδ
  scale := by
    rw [hef, correction, mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one, hb]
  change := by rw [hef, heg]; exact T.lim 1

end Twist
end ScottishBook.Question02.Carry
end
end
