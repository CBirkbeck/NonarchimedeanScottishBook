module

public import LocalPerfectoid.Questions.Q40.GoodReduction
public import LocalPerfectoid.Questions.Q09.Descent

/-!
# Integral splittings for a sequence of covers

For each fixed stage, compose one-step module retractions for all later
stages. This gives a module retraction from the algebraic direct limit.
For faithfully flat projective transitions the splittings need no division
by the degrees of the covers.
-/

@[expose] public section

namespace ScottishForty.GoodReduction

variable {B : ℕ → Type*} [∀ i, CommRing (B i)]
    (σ : ∀ i j : ℕ, i ≤ j → B i →+* B j) [DirectedSystem B (σ · · ·)]

local notation "ι" => DirectLimit.Ring.of B σ

/-- A tower split at each successive step admits an integral retraction
onto any chosen finite stage, linear over that stage. -/
theorem stage_split
    (hs : ∀ i, ∃ r : B (i + 1) →+ B i, r 1 = 1 ∧
      ∀ a x, r (σ i (i + 1) (Nat.le_succ i) a * x) = a * r x) (i : ℕ) :
    ∃ r : DirectLimit B σ →+ B i, r 1 = 1 ∧
      ∀ a x, r (ι i a * x) = a * r x := by
  choose t ht hl using hs
  let u : ∀ j, B j →+ B i := Nat.rec (motive := fun j ↦ B j →+ B i)
    (σ 0 i (Nat.zero_le i)).toAddMonoidHom
    (fun j prev ↦ if h : j + 1 ≤ i then (σ (j + 1) i h).toAddMonoidHom else prev.comp (t j))
  have early (j : ℕ) (h : j ≤ i) (x : B j) : u j x = σ j i h x := by
    cases j with
    | zero => rfl
    | succ j => simp only [u, dite_eq_left h]; rfl
  have late (j : ℕ) (h : i ≤ j) (x : B (j + 1)) : u (j + 1) x = u j (t j x) := by
    have hn : ¬ j + 1 ≤ i := Nat.not_succ_le_self j ∘ (fun e ↦ le_trans e h)
    simp only [u, dite_eq_right hn, AddMonoidHom.comp_apply]
  have step (j : ℕ) (x : B j) : u j x = u (j + 1) (σ j (j + 1) (Nat.le_succ _) x) := by
    rcases lt_or_ge j i with h | h
    · rw [early j h.le, early (j + 1) h, DirectedSystem.map_map' σ]
    · have he : t j (σ j (j + 1) (Nat.le_succ _) x) = x := by
        simpa only [mul_one, ht] using hl j x 1
      rw [late j h, he]
  have comp (j k : ℕ) (h : j ≤ k) (x : B j) : u j x = u k (σ j k h x) := by
    induction h with
    | refl => rw [DirectedSystem.map_self' σ]
    | @step k h ih =>
      rw [← DirectedSystem.map_map' σ h (Nat.le_succ k), ← step, ih]
  have linear (j : ℕ) (h : i ≤ j) (a : B i) (x : B j) :
      u j (σ i j h a * x) = a * u j x := by
    induction h with
    | refl => rw [early i le_rfl, early i le_rfl, DirectedSystem.map_self' σ,
        DirectedSystem.map_self' σ, DirectedSystem.map_self' σ]
    | @step j h ih =>
      rw [late j h, late j h, ← DirectedSystem.map_map' σ h (Nat.le_succ j), hl, ih]
  let r : DirectLimit B σ →+ B i :=
    { toFun := DirectLimit.lift σ (u · ·) comp
      map_zero' := DirectLimit.lift_zero u comp
      map_add' := DirectLimit.lift_add u comp }
  have hr (j : ℕ) (x : B j) : r (ι j x) = u j x := rfl
  refine ⟨r, ?_, ?_⟩
  · rw [← map_one (ι i), hr, early i le_rfl, map_one]
  · intro a x
    obtain ⟨j, b, hb⟩ := DirectLimit.exists_eq_mk σ x
    change x = ι j b at hb
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [hb, ← DirectLimit.Ring.of_f (f := σ) hik a,
      ← DirectLimit.Ring.of_f (f := σ) hjk b, ← map_mul, hr, hr, linear]

/-- Projective faithfully flat transition maps suffice, including finite
locally free covers of degree divisible by the residue characteristic. -/
theorem stage_split_projective
    (hproj : ∀ i, letI := (σ i (i + 1) (Nat.le_succ i)).toAlgebra;
                   Module.Projective (B i) (B (i + 1)))
    (hff : ∀ i, (σ i (i + 1) (Nat.le_succ i)).FaithfullyFlat) (i : ℕ) :
    ∃ r : DirectLimit B σ →+ B i, r 1 = 1 ∧
      ∀ a x, r (ι i a * x) = a * r x := by
  refine stage_split σ ?_ i
  intro j
  let := (σ j (j + 1) (Nat.le_succ j)).toAlgebra
  have : Module.Projective (B j) (B (j + 1)) := hproj j
  have : Module.FaithfullyFlat (B j) (B (j + 1)) := hff j
  obtain ⟨r, hr⟩ := ScottishNine.linear_splitting (B j) (B (j + 1))
  exact ⟨r.toAddMonoidHom, hr, fun a x ↦ r.map_smul a x⟩

end ScottishForty.GoodReduction
