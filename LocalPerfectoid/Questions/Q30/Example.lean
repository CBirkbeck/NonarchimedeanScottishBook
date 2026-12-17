module

public import LocalPerfectoid.Questions.Q30.Symbols
public import LocalPerfectoid.Questions.Q30.Ordinary
public import LocalPerfectoid.Questions.Q30.Principal
public import Mathlib.Algebra.Field.ZMod

/-! # The concrete constrained annulus and its nonnoetherian stalk
We construct Graph.Inputs directly by first differentiating the residue
field, then the Laurent polynomials, then the ordinary completion. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Correction Radii Graph TauCeti.Huber TauCeti.ValuationSpectrum

variable {F : Type} [Field F]

abbrev Base (F : Type) [Field F] := R (Residue F) a b
abbrev Fibre (F : Type) [Field F] (t : ℝ) := R (Residue F) t t

def partialAt (i : ℕ) : Residue F →+ Fibre F (s i) :=
  Rational.diff (c (s i) (s i)) (weights (s i) i)

theorem partial_rule (i : ℕ) (x y : Residue F) :
    partialAt i (x * y) = c (s i) (s i) x * partialAt i y +
      c (s i) (s i) y * partialAt i x := by
  exact Rational.leibniz _ _ x y

theorem partial_bound (i : ℕ) (x : Residue F) : ‖partialAt i x‖ ≤ 1 := by
  exact diff_bound (σ := Var) (F := F) (K := Fibre F (s i)) (c (s i) (s i))
    (weights (s i) i) (fun _ h ↦ const_norm h) (weights_le i) x

theorem partial_symbol (i j : ℕ) (z : Letter) :
    partialAt i (symbol j z : Residue F) = weights (s i) i (j, z) := by
  exact Rational.diff_X _ _ (j, z)

theorem partial_one (i : ℕ) : partialAt i (1 : Residue F) = 0 := by
  have h := partial_rule i (1 : Residue F) 1
  simp only [map_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

abbrev tests (F : Type) [Field F] : Tests (Base F) where
  S i := Fibre F (s i)
  res i := ev (a_lt_s i).le (s_lt_b i).le
  d i := D (partialAt i) (a_lt_s i).le (s_lt_b i).le (partial_bound i)
  inj _ := ev_inj _ _
  cont _ := ev_cont _ _
  dc _ := D_cont ..
  rule i := D_rule _ _ _ _ (partial_rule i)

theorem test_term (i : ℕ) (z : Exp) (x : Residue F) :
    (tests F).d i (term z x) = term z 1 * partialAt i x :=
  D_term (partialAt i) (a_lt_s i).le (s_lt_b i).le (partial_bound i) z x

theorem test_const (i : ℕ) (z : Exp) : (tests F).d i (term z 1) = 0 := by
  rw [test_term, partial_one, mul_zero]

theorem initial (i n : ℕ) :
    partialAt i (symbol i (.initial n) : Residue F) = term (⌈s i * n⌉, n) 1 := by
  rw [partial_symbol, weights, extra, ite_eq_left rfl, Letter.deriv, value_cons, value_nil,
    add_zero,
    Term.eval, power_eq, List.map_nil, List.prod_nil, mul_one]

def H (i : ℕ) := (stalk_scales i).choose
def N (i : ℕ) := (stalk_scales i).choose_spec.choose
def shift (i n : ℕ) : ℤ := (H i - 1) * n - ⌈s i * (n * N i : ℕ)⌉
def outer (i : ℕ) : Exp := (-H i, -(N i : ℤ))
def pos (i n : ℕ) : Exp := ((H i - 1) * n, (n * N i : ℕ))

theorem shift_nonneg (i n : ℕ) : 0 ≤ shift i n :=
  (stalk_scales i).choose_spec.choose_spec.2.2.2 n

theorem a_le_b : a ≤ b := ((a_lt_s 0).trans (s_lt_b 0)).le

theorem inverse_power (i n : ℕ) :
    (term (pos i n) 1 : Base F) * (term (1, 0) 1 * term (outer i) 1) ^ n = 1 := by
  have eq : pos i n + n • ((1, 0) + outer i) = 0 := by
    ext <;> simp [outer, pos]; ring
  have hu : (unit (pos i n) : (Base F)ˣ) * (unit (1, 0) * unit (outer i)) ^ n = 1 := by
    rw [unit_mul, unit_pow, unit_mul, eq]
    exact Units.ext term_one
  exact congrArg (fun z : (Base F)ˣ ↦ z.val) hu

def v (i n : ℕ) : Base F :=
  term (shift i n, 0) (symbol i (.initial (n * N i)))

theorem bounded (i n : ℕ) : ‖v (F := F) i n‖ ≤ 1 := by
  unfold v
  rw [term_const]
  apply (norm_mul_le_of_le _ (const_le _)).trans (one_mul _).le
  rw [norm_term _ one_ne_zero]
  have h : (0 : ℝ) ≤ shift i n := by exact_mod_cast shift_nonneg i n
  simp [W, wt, Real.exp_le_one_iff, h]

theorem diagonal (i n j : ℕ) :
    (tests F).d j (v i n) = if j = i then (tests F).res j (term (pos i n) 1) else 0 := by
  rw [v, test_term]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, initial, term_mul, one_mul]
    have e : (shift i n, (0 : ℤ)) + (⌈s i * (n * N i : ℕ)⌉, ((n * N i : ℕ) : ℤ)) =
        pos i n := by simp [shift, pos]
    rw [e]
    exact (ev_term (a_lt_s i).le (s_lt_b i).le _ _).symm
  rw [ite_eq_right h, partial_symbol, weights, extra, ite_eq_right (Ne.symm h), mul_zero]

local instance atB : NontriviallyNormedField (Fibre F b) := field irrational_b

theorem disc (i : ℕ) : ‖ev a_le_b le_rfl (term (outer i) 1 : Base F)‖ ≤ 1 := by
  have h : (H i : ℝ) < b * N i := (stalk_scales i).choose_spec.choose_spec.2.1
  rw [ev_term, norm_term _ one_ne_zero, W, max_self, wt, Real.exp_le_one_iff]
  simp only [outer, Int.cast_neg, Int.cast_natCast, neg_neg, mul_neg]
  exact sub_nonpos.mpr h.le

def inputs (F : Type) [Field F] : Inputs (tests F) (Fibre F b) where
  ev := ev a_le_b le_rfl
  inj := ev_inj _ _
  norm := ev_le _ _
  π := term (1, 0) 1
  unit := (unit (1, 0)).isUnit
  small := by
    rw [norm_term _ one_ne_zero]
    simp [W, wt, Real.exp_lt_one_iff]
  dπ j := test_const j _
  u i := term (outer i) 1
  du _ j := test_const j _
  disc i := disc i
  v := v
  w i n := term (pos i n) 1
  inv := inverse_power
  bounded := bounded
  dv := diagonal

abbrev A (F : Type) [Field F] := RingOf (tests F)

instance tateRing : IsTateRing (A F) := (inputs F).isTate

theorem faithful : Function.Injective (inputs F).coordinates.ρ := (inputs F).injective

theorem domain : IsDomain (A F) :=
  Function.Injective.isDomain _ (faithful (F := F))

theorem nonuniform (p : ℕ) [Fact p.Prime] [CharP F p] : ¬IsUniform (A F) := by
  have : CharP (Fibre F b) p := charP_of_injective_ringHom
    (c (k := Residue F) b b).injective p
  exact (inputs F).coordinates.not_uniform_of_isometry p (RingHom.id _) isometry_id

theorem stalk (P : PairOfDefinition (A F)) {Ap : Subring (A F)}
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) :
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp (inputs F).coordinates.ρ (inputs F).coordinates.continuous_scalar)) :=
  (inputs F).stalk P hAp

theorem char_p (p : ℕ) [CharP F p] : CharP (A F) p := by
  have : CharP (Fibre F b) p := charP_of_injective_ringHom
    (c (k := Residue F) b b).injective p
  exact (inputs F).coordinates.ρ.charP faithful p

theorem closed_mul (p : ℕ) [Fact p.Prime] [CharP F p] (g : A F) (hg : g ≠ 0) :
    Topology.IsClosedEmbedding (fun y : A F ↦ g * y) := by
  have : Nontrivial (Base F) := NormOneClass.nontrivial
  have : CharP (Base F) p := charP_of_injective_ringHom (c (k := Residue F) a b).injective p
  exact Graph.isClosedEmbedding_mul p (gaussNorm le_rfl a_le_b) (gaussNorm a_le_b le_rfl)
    (endpoints a_le_b) g hg

/-- An unconditional example in each prime characteristic. The proof
of strong noetherianity for this same domain is in `Strong.lean`. -/
theorem example_at_prime (p : ℕ) [Fact p.Prime] :
    let B := A (ZMod p)
    CompleteSpace B ∧ IsTateRing B ∧ IsDomain B ∧ CharP B p ∧ ¬IsUniform B ∧
    Function.Injective (inputs (ZMod p)).coordinates.ρ ∧
    ∃ x : spa (powerBoundedSubring B), ∀ P : PairOfDefinition B,
      ¬IsNoetherianRing
      ((presentationLimitPresheafInCommRingCat P (powerBoundedSubring B)).stalk x) := by
  let B := A (ZMod p)
  have hb : ∀ ⦃x⦄, x ∈ powerBoundedSubring B → IsPowerBounded x :=
    fun _ hx ↦ mem_powerBoundedSubring.mp hx
  exact ⟨inferInstance, inferInstance, domain, char_p p, nonuniform p, faithful, _,
    fun P ↦ stalk P hb⟩

end ScottishThirty.Annulus
end
