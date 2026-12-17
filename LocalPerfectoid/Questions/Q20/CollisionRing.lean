module
public import LocalPerfectoid.Questions.Q20.CollisionAction

/-! # Equivariant tuples compatible wherever two roots coincide -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

variable (A G : Type) [CommRing A] [Group G] {P Λ : Type} [CommRing P]
    [Algebra A P] [MulSemiringAction G P] [SMulCommClass G A P] [MulAction G Λ]

/-- The invariant algebra with algebraic radical collision conditions. -/
def tuples (t : Λ → P) : Subalgebra A (Λ → P) where
  carrier := {z | (∀ i j, z i - z j ∈ (Ideal.span {t i - t j}).radical) ∧
    ∀ (g : G) i, g • z i = z (g • i)}
  algebraMap_mem' a := by
    refine ⟨fun i j ↦ ?_, fun g i ↦ ?_⟩
    · change algebraMap A P a - algebraMap A P a ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    change g • algebraMap A P a = algebraMap A P a
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  add_mem' := by
    rintro x y ⟨hx, he⟩ ⟨hy, hf⟩
    refine ⟨(Descent.collision t).add_mem hx hy, fun g i ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, smul_add, he, hf]
  mul_mem' := by
    rintro x y ⟨hx, he⟩ ⟨hy, hf⟩
    refine ⟨(Descent.collision t).mul_mem hx hy, fun g i ↦ ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, smul_mul', he, hf]

theorem mem_tuples (t z : Λ → P) : z ∈ tuples A G t ↔
    (∀ i j, z i - z j ∈ (Ideal.span {t i - t j}).radical) ∧
    ∀ (g : G) i, g • z i = z (g • i) := Iff.rfl

/-- The root tuple itself. -/
def rootsTuple (t : Λ → P) (ht : ∀ (g : G) i, g • t i = t (g • i)) :
    tuples A G t :=
  ⟨t, fun _ _ ↦ Ideal.le_radical (Ideal.mem_span_singleton_self _), ht⟩

@[simp] theorem rootsTuple_val (t : Λ → P) (ht : ∀ (g : G) i, g • t i = t (g • i)) :
    (rootsTuple A G t ht).val = t := rfl

end ScottishTwenty.Ordinary
end
