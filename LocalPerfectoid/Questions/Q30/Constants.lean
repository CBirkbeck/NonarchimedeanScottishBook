module

public import LocalPerfectoid.Questions.Q30.Noetherian

/-! # Trivially valued constants and the Frobenius estimate on a piece

The residue field itself has nonzero derivatives. Its Frobenius image
provides a field of horizontal scalars in every characteristic p piece.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii

variable {F : Type} [Field F] {l r : ℝ} (h : l ≤ r) (hb : l < b)

/-- Forgetting equations at the finitely many free indices. -/
def forgetFree : RingOf (inner F h) →+* piece F h hb :=
  (ambientMap _).codRestrict _ (fun x i _ t ht ↦ test x i t ht)

def graphMonomial (m : Exp) : piece F h hb :=
  forgetFree h hb (Graph.pure (term m 1) (inner_term h m))

theorem graphMonomial_empty (m : Exp) :
    Ambient.coeff (graphMonomial (F := F) h hb m).val ∅ = term m 1 := rfl

theorem piece_tate : TauCeti.Huber.IsTateRing ↥(piece F h hb) :=
  Interval.tate (inner F h) (free hb) (pi_unit _ _ _) (fun i _ ↦ inner_term h _ i)
    (pi_small _ _ _)

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
theorem horizontal (a : Residue F) (i : ℕ) : (inner F h).d i (c l r (a ^ p)) = 0 := by
  change (if hi : l ≤ s i then probe le_rfl h hi else 0) (c l r (a ^ p)) = 0
  split
  · rw [probe_c]
    unfold tangent derivative
    rw [diff_pow_zero]
  rfl

def horizontalHom : Residue F →+* RingOf (inner F h) where
  toFun a := Graph.pure _ (horizontal h p a)
  map_one' := by
    apply scalar_inj
    change c l r ((1 : Residue F) ^ p) = (scalar (inner F h)) 1
    rw [one_pow, map_one, map_one]
  map_zero' := by
    apply scalar_inj
    change c l r ((0 : Residue F) ^ p) = (scalar (inner F h)) 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero, map_zero, map_zero]
  map_mul' a b := by
    apply scalar_inj
    rw [base_mul]
    exact (congrArg (c l r) (mul_pow a b p)).trans (map_mul _ _ _)
  map_add' a b := by
    apply scalar_inj
    rw [map_add]
    exact (congrArg (c l r) (add_pow_char a b p)).trans (map_add _ _ _)

def constants : Residue F →+* piece F h hb := (forgetFree h hb).comp (horizontalHom h p)

theorem norm_constants (a : Residue F) (ha : a ≠ 0) : ‖constants h hb p a‖ = 1 := by
  change ‖Graph.pure _ (horizontal h p a)‖ = _
  rw [pure_norm, const_norm (pow_ne_zero _ ha)]

theorem piece_char : CharP ↥(piece F h hb) p := by
  have : Nontrivial ↥(piece F h hb) := by
    refine ⟨constants h hb p 1, 0, fun e ↦ ?_⟩
    have hn := norm_constants (F := F) h hb p 1 one_ne_zero
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  exact charP_of_injective_ringHom (constants (F := F) h hb p).injective p

theorem coefficient_constants (a : Residue F) (J : Finset ℕ) :
    Ambient.coeff (constants h hb p a).val J = if J = ∅ then c l r (a ^ p) else 0 := by
  change (if J = ∅ then c l r (a ^ p) else if J = {0} then 0 else 0) = _
  simp

theorem frobenius_estimate (x : piece F h hb) (a : Residue F)
    (hx : ‖Ambient.coeff x.val ∅ - c l r a‖ < 1) :
    ‖x ^ p - constants h hb p a‖ < 1 := by
  have := section_char (F := F) l r p
  have hp := (Fact.out : p.Prime).ne_zero
  refine lt_of_le_of_lt ?_ (pow_lt_one₀ (norm_nonneg _) hx hp)
  apply Ambient.norm_le (x ^ p - constants h hb p a).val
  intro J
  change ‖Ambient.coeff (x ^ p).val J - Ambient.coeff (constants h hb p a).val J‖ ≤ _
  rw [Interval.coeff_pow, coefficient_constants]
  split
  · rw [map_pow, ← sub_pow_char]
    exact norm_pow_le' _ (Nat.pos_of_ne_zero hp)
  rw [sub_self, norm_zero]
  exact pow_nonneg (norm_nonneg _) _

end ScottishThirty.Annulus
end
