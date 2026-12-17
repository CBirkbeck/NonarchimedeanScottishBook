module

public import LocalPerfectoid.Questions.Q40.NodeProjective
public import Mathlib.Order.DirectedInverseSystem

/-!
# A power tower with a varying nodal parameter

The unit relating the initial boundary equation to a compatible sequence
of roots can be absorbed in the first horizontal coordinate. We allow an
arbitrary multiplier at every stage.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node

variable {R : Type} [CommRing R] (p : ℕ) (q u : ℕ → R)
    (d : ∀ i : ℕ, q i = u i * q (i + 1) ^ p)

abbrev Stage (q : ℕ → R) (i : ℕ) := Ring (q i)

include d in
def step (i : ℕ) : Stage q i →ₐ[R] Stage q (i + 1) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval
    ![algebraMap R (Stage q (i + 1)) (u i) * x (q (i + 1)) ^ p, y (q (i + 1)) ^ p]) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      simp [equation, mul_assoc, ← mul_pow, relation, d i])

theorem step_x (i : ℕ) : step p q u d i (x (q i)) =
    algebraMap R (Stage q (i + 1)) (u i) * x (q (i + 1)) ^ p := by
  change MvPolynomial.aeval
    ![algebraMap R (Stage q (i + 1)) (u i) * x (q (i + 1)) ^ p, y (q (i + 1)) ^ p]
    (MvPolynomial.X 0) = _
  simp

theorem step_y (i : ℕ) : step p q u d i (y (q i)) = y (q (i + 1)) ^ p := by
  change MvPolynomial.aeval
    ![algebraMap R (Stage q (i + 1)) (u i) * x (q (i + 1)) ^ p, y (q (i + 1)) ^ p]
    (MvPolynomial.X 1) = _
  simp

theorem step_adjoin (i : ℕ) (a : Stage q i) :
    step p q u d i a ∈ Algebra.adjoin R (Set.range fun w : Stage q (i + 1) ↦ w ^ p) := by
  induction a using branch_induction with
  | hadd a b ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | hsmul r a ha =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ ha r
  | hx n =>
    rw [map_pow, step_x]
    apply pow_mem
    apply mul_mem (Subalgebra.algebraMap_mem _ _)
    exact Algebra.subset_adjoin ⟨x (q (i + 1)), rfl⟩
  | hy n =>
    rw [map_pow, step_y]
    apply pow_mem
    exact Algebra.subset_adjoin ⟨y (q (i + 1)), rfl⟩

def chain (i j : ℕ) (h : i ≤ j) : Stage q i →ₐ[R] Stage q j :=
  Nat.leRec (motive := fun k _ ↦ Stage q i →ₐ[R] Stage q k) (AlgHom.id R _)
    (fun {k} _ f ↦ (step p q u d k).comp f) h

theorem chain_id (i : ℕ) : chain p q u d i i le_rfl = AlgHom.id R _ :=
  Nat.leRec_self _ _

theorem chain_succ {i j : ℕ} (h : i ≤ j) :
    chain p q u d i (j + 1) (Nat.le_succ_of_le h) =
      (step p q u d j).comp (chain p q u d i j h) :=
  Nat.leRec_succ _ _ h

theorem chain_step (i : ℕ) : chain p q u d i (i + 1) (Nat.le_succ i) = step p q u d i := by
  rw [chain_succ p q u d (le_refl _), chain_id, AlgHom.comp_id]

theorem chain_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    chain p q u d i k (h.trans h') =
      (chain p q u d j k h').comp (chain p q u d i j h) := by
  induction h' with
  | refl => rw [chain_id, AlgHom.id_comp]
  | step he ih =>
    rw [chain_succ p q u d (h.trans he), ih, chain_succ p q u d he, AlgHom.comp_assoc]

def transition (i j : ℕ) (h : i ≤ j) : Stage q i →+* Stage q j :=
  (chain p q u d i j h).toRingHom

instance system : DirectedSystem (Stage q) (transition p q u d · · ·) where
  map_self i a := by unfold transition; rw [chain_id]; rfl
  map_map i j k h h' a := by unfold transition; rw [chain_comp p q u d h h']; rfl

end ScottishForty.Node
end
