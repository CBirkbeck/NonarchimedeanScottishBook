module
public import LocalPerfectoid.Questions.Q20.TraceAction
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Extension of the group trace by arbitrary base change -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function MulSemiringAction

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]

open TensorProduct
variable [SMulCommClass G A B] {t : B →ₗ[A] A}
    (ht : ∀ x, algebraMap A B (t x) = ∑ g : G, g • x) (S : Type) [CommRing S] [Algebra A S]
local notation "T" => S ⊗[A] B

omit [Fintype G] in
lemma base_action :
    ∃ (_ : MulSemiringAction G (T)) (_ : SMulCommClass G S (T)),
      ∀ (g : G) (s : S) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b) := by
  let f := fun g : G ↦ Algebra.TensorProduct.map (AlgHom.id A S) (toAlgHom A B g)
  have f_tmul (g : G) (s : S) (b : B) :
      f g (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b) := rfl
  have h1 (x : T) : f 1 x = x := by
    induction x with
    | tmul s b => rw [f_tmul, one_smul]
    | add x y hx hy => rw [map_add, hx, hy]
  have hm (g h : G) (x : T) : f (g * h) x = f g (f h x) := by
    induction x with
    | tmul s b => rw [f_tmul, f_tmul, f_tmul, mul_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  obtain ⟨act, he⟩ := action G (fun g ↦ (f g).toRingHom) h1 hm
  have hc : SMulCommClass G S (T) := by
    constructor
    intro g s x
    rw [he, he, Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    change f g (s ⊗ₜ[A] (1 : B)) = s ⊗ₜ[A] (1 : B)
    rw [f_tmul, MulSemiringAction.smul_one]
  exact ⟨act, hc, fun g s b ↦ he g (s ⊗ₜ[A] b)⟩

include ht in
theorem trace_base :
    ∃ (_ : MulSemiringAction G (T)) (_ : SMulCommClass G S (T)) (t' : (T) →ₗ[S] S),
      (∀ x, algebraMap S (T) (t' x) = ∑ g : G, g • x) ∧
      (∀ (g : G) (s : S) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b)) ∧
      ∀ x, t' (1 ⊗ₜ[A] x) = algebraMap A S (t x) := by
  obtain ⟨act, hc, he⟩ := base_action G (A := A) (B := B) S
  let l := (AlgebraTensorModule.rid A S S).toLinearMap.comp (t.baseChange S)
  have hl (s : S) (b : B) : l (s ⊗ₜ[A] b) = t b • s := rfl
  refine ⟨act, hc, l, ?_, he, fun b ↦ by rw [hl, Algebra.smul_def, mul_one]⟩
  intro x
  induction x with
  | tmul s b =>
    rw [hl]
    change (t b • s) ⊗ₜ[A] (1 : B) = _
    rw [smul_tmul, Algebra.smul_def, mul_one, ht, tmul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ (he g s b).symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    simp only [smul_add, Finset.sum_add_distrib]

include ht in
theorem trace_tensor :
    ∃ (_ : MulSemiringAction G (T)) (_ : SMulCommClass G S (T)) (t' : (T) →ₗ[S] S),
      (∀ x, algebraMap S (T) (t' x) = ∑ g : G, g • x) ∧
      ∀ x, t' (1 ⊗ₜ[A] x) = algebraMap A S (t x) := by
  obtain ⟨act, hc, l, hl, _, ht'⟩ := trace_base G ht S
  exact ⟨act, hc, l, hl, ht'⟩

end ScottishTwenty.Shell
end
