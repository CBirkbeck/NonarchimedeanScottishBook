module

public import LocalPerfectoid.Questions.Q27.Seq

/-! # Seminormality by uniqueness of the root in the reduced boundary algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open ScottishTwenty ScottishTwenty.Shell

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)] [∀ i, IsUltrametricDist (E i)]

private theorem scalar_swan : SwanSeminormal K := by
  intro x y h
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 2) (by simpa using h.symm)
    exact ⟨0,by simp,by simp [hy]⟩
  refine ⟨y/x,?_,?_⟩
  · rw [div_pow,← h,div_eq_iff (pow_ne_zero _ hx)]
    ring
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hx),h]
    ring

/-- The cube of the difference already vanishes if two elements have
equal squares and cubes. Power multiplicativity detects this in the quotient. -/
private theorem boundary_eq (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ))
    (a b : Corona E (ones E)) (h : a^2 = b^2) (h' : a^3 = b^3) : a = b := by
  have hz : (a-b)^3 = 0 := by
    linear_combination 4 * h' - (3 * (a+b)) * h
  have hn := Corona.pmul (ones E) hp (a-b) (n := 3) (by decide)
  change ‖(a-b)^3‖ = ‖a-b‖^3 at hn
  rw [hz,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn.symm))

theorem swan (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) (hs : ∀ i, SwanSeminormal (E i)) :
    SwanSeminormal (Seq K E) := by
  intro x y h
  obtain ⟨c,hc,hc'⟩ := scalar_swan K (lim K E x) (lim K E y) (by
    simp only [← map_pow,h])
  choose z hz hz' using fun i ↦ hs i (eval K E i x) (eval K E i y) (by
    simp only [← map_pow,h])
  let w : Box E (ones E) := Box.ofFn (ones E) z (r := Real.sqrt ‖x‖) fun i ↦ by
    apply Real.le_sqrt_of_sq_le
    rw [← hp i (z i) (by decide : 1 ≤ 2),hz]
    exact eval_le K E i _
  have hw : w ^ 2 = x.val.1 := Box.ext fun i ↦ by rw [map_pow]; exact hz i
  have hw' : w ^ 3 = y.val.1 := Box.ext fun i ↦ by rw [map_pow]; exact hz' i
  have hm : Corona.red w = Corona.red (diag K E c) := by
    apply boundary_eq E hp
    · rw [←map_pow,←map_pow,←map_pow,hw,hc]; exact x.property
    · rw [←map_pow,←map_pow,←map_pow,hw',hc']; exact y.property
  exact ⟨⟨(w,c),hm⟩,Subtype.ext (Prod.ext hw hc),Subtype.ext (Prod.ext hw' hc')⟩

end ScottishTwentySeven
