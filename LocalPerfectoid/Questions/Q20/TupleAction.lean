module

public import LocalPerfectoid.Questions.Q20.CollisionRing

/-! # The simultaneous action on the algebraic collision algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Descent

variable {P Λ : Type} [CommRing P] {G : Type} [Group G]
    [MulSemiringAction G P] [MulAction G Λ]
    {t : Λ → P}

def turn (g : G) (z : Λ → P) (i : Λ) : P := g • z (g⁻¹ • i)

theorem turn_mem (ht : ∀ (g : G) i, g • t i = t (g • i)) (g : G) {z : Λ → P}
    (hz : z ∈ collision t) : turn g z ∈ collision t := by
  intro i j
  obtain ⟨n, hn⟩ := hz (g⁻¹ • i) (g⁻¹ • j)
  have h := map_dvd (MulSemiringAction.toRingHom G P g) (Ideal.mem_span_singleton.mp hn)
  rw [map_sub, map_pow, map_sub] at h
  change g • t _ - g • t _ ∣ (turn g z i - turn g z j) ^ n at h
  rw [ht, ht, smul_inv_smul, smul_inv_smul] at h
  exact ⟨n, Ideal.mem_span_singleton.mpr h⟩

@[instance_reducible] def tupleAction (ht : ∀ (g : G) i, g • t i = t (g • i)) :
    MulSemiringAction G (collision t) where
  smul g z := ⟨turn g z.val, turn_mem ht g z.property⟩
  one_smul z := Subtype.ext (funext fun i ↦ by
    change turn (1 : G) z.val i = z.val i
    simp [turn])
  mul_smul g h z := Subtype.ext (funext fun i ↦ by
    change turn (g * h) z.val i = turn g (turn h z.val) i
    simp [turn, mul_smul])
  smul_add g z u := Subtype.ext (funext fun i ↦ by
    change turn g (z.val + u.val) i = turn g z.val i + turn g u.val i
    simp [turn, smul_add])
  smul_mul g z u := Subtype.ext (funext fun i ↦ by
    change turn g (z.val * u.val) i = turn g z.val i * turn g u.val i
    simp [turn, smul_mul'])
  smul_zero g := Subtype.ext (funext fun i ↦ by
    change turn g (0 : Λ → P) i = 0
    simp [turn])
  smul_one g := Subtype.ext (funext fun i ↦ by
    change turn g (1 : Λ → P) i = 1
    simp [turn])

variable (A : Type) [CommRing A] [Algebra A P] [SMulCommClass G A P]

theorem turn_fixed {z : Λ → P} (hz : z ∈ tuples A G t) (g : G) :
    turn g z = z := by
  funext i
  exact (hz.2 g (g⁻¹ • i)).trans (congrArg z (smul_inv_smul g i))

theorem tuple_of_fixed {z : Λ → P} (hz : z ∈ collision t)
    (h : ∀ g : G, turn g z = z) : z ∈ tuples A G t := by
  refine ⟨hz, fun g i ↦ ?_⟩
  have e := congrFun (h g) (g • i)
  simpa only [turn, inv_smul_smul] using e

end ScottishTwenty.Ordinary
end
