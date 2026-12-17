module

public import LocalPerfectoid.Questions.Q30.UniformWitness
public import Mathlib.RingTheory.Ideal.Height
import LocalPerfectoid.Questions.Q30.Local

/-!
# The principal support on the horizontal annulus

The partial derivative with respect to a root variable is contractive on
the entire annulus. Thus testing its vanishing at the threshold suffices
to test vanishing at the outer endpoint too. This permits division by
the disc coordinate inside the closed graph.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation
open Annulus Radii Disc UniformSpace Filter Topology

variable {F : Type} [Field F]

def rootWeight (i : ℕ) (u : Var) : Base F :=
  open scoped Classical in if u = root i then 1 else 0

def rootD (i : ℕ) : Residue F →+ Base F :=
  Rational.diff (c a b) (rootWeight i)

theorem rootD_le (i : ℕ) (x : Residue F) : ‖rootD i x‖ ≤ 1 := by
  apply diff_bound _ _ (fun _ h ↦ const_norm h)
  intro u
  unfold rootWeight
  split <;> simp

theorem rootD_cont (i : ℕ) :
    Continuous (dPoly (rootD i) : Poly (Residue F) a b →+ Base F) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul]
    exact dPoly_interval _ le_rfl a_le_b le_rfl (rootD_le i) x

/-- Partial differentiation on the full annulus in the root coordinate. -/
def rootPartial (i : ℕ) : Base F →+ Base F :=
  (dPoly (rootD i)).extension (rootD_cont i)

theorem ev_rootPartial {t : ℝ} (hl : a ≤ t) (hr : t ≤ b) (i : ℕ) (x : Base F) :
    ev hl hr (rootPartial i x) = derive hl hr (dv F t i) (dv_bound F t i) x := by
  have hc : Continuous (rootPartial (F := F) i) := AddMonoidHom.continuous_extension _ _
  refine Completion.induction_on x (isClosed_eq ((ev_cont hl hr).comp hc)
    (derive_cont _ _ _ _)) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz => rw [Completion.coe_add,map_add,map_add,map_add,hy,hz]
  | hm j u =>
    change ev hl hr (rootPartial i (term j u)) =
      derive hl hr (dv F t i) (dv_bound F t i) (term j u)
    have eq : rootPartial i (term j u) = term j 1 * rootD i u :=
      (AddMonoidHom.extension_coe _ (rootD_cont i) _).trans (dPoly_mono (rootD i) j u)
    rw [eq, map_mul, ev_term, derive, D_term]
    refine congrArg (term j 1 * ·)
      (map_diff (F := F) (c a b) (c t t) (rootWeight i) (dv F t i) (ev hl hr)
        (ev_c hl hr) ?_ u)
    intro v
    simp only [rootWeight, dv]
    split <;> simp

theorem partialB_zero_iff (i : ℕ) (x : Base F) :
    partialB i x = 0 ↔ partialS i x = 0 := by
  rw [partialB, partialS, ← ev_rootPartial, ← ev_rootPartial,
    map_eq_zero_iff _ (ev_inj _ _), map_eq_zero_iff _ (ev_inj _ _)]

private def shiftDown (x : ambient F) : ambient F :=
  Patching.Restricted.ofCoeff (fun μ ↦ entry (μ 0 + 1) x) (by
    have e : Function.Injective (fun μ : Fin 1 →₀ ℕ ↦ μ 0) :=
      (Finsupp.uniqueEquiv (0 : Fin 1)).injective
    have ht := (entry_null x).comp (tendsto_add_atTop_nat 1)
    rw [← Nat.cofinite_eq_atTop] at ht
    exact ht.comp e.tendsto_cofinite)

private theorem entry_shiftDown (x : ambient F) (n : ℕ) :
    entry n (shiftDown x) = entry (n+1) x := by
  change entry ((Finsupp.single (0 : Fin 1) n) 0 + 1) x = _
  rw [Finsupp.single_eq_same]

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)

theorem X_mem : (Disc.X : ambient F) ∈ horizontal w hw := by
  intro i
  simp only [condition, Along, entry_X]
  refine ⟨by simp, by simp, ?_⟩
  intro n
  have h₁ : partialS i (1 : Base F) = 0 := by rw [← term_one, partialS, derive_term]
  have h₂ : act w hw i (1 : Base F) = 0 := by rw [← term_one, act, derive_term]
  split <;> split <;> simp [h₁, h₂]

/-- The horizontal disc coordinate. -/
def discX : Ring w hw := ⟨Disc.X, X_mem w hw⟩

theorem discX_ne_zero : discX w hw ≠ 0 := by
  intro h
  have e := congrArg (fun z : Ring w hw ↦ entry 1 z.val) h
  change entry 1 (Disc.X : ambient F) = entry 1 0 at e
  have he := congrArg norm e
  simp at he

private theorem shiftDown_mem (f : Ring w hw) (hf : entry 0 (f : ambient F) = 0) :
    shiftDown f.val ∈ horizontal w hw := by
  intro i
  have he := (f.property i).2.2
  have h : partialS i (entry 1 f.val) = 0 := by
    simpa only [zero_add, hf, map_zero, mul_zero] using he 0
  simp only [condition, Along, entry_shiftDown]
  exact ⟨(partialB_zero_iff i _).mpr h, h, fun n ↦ he (n+1)⟩

theorem eq_X_mul (f : Ring w hw) (hf : entry 0 (f : ambient F) = 0) :
    ∃ g : Ring w hw, f = discX w hw * g := by
  refine ⟨⟨shiftDown f.val, shiftDown_mem w hw f hf⟩, ?_⟩
  apply Subtype.ext
  change f.val = Disc.X * shiftDown f.val
  rw [mul_comm]
  apply Disc.ext
  rintro (_|n)
  · rw [hf, entry_zero_mul_X]
  · rw [entry_mul_X, entry_shiftDown]

theorem X_dvd_iff (f : Ring w hw) :
    discX w hw ∣ f ↔ entry 0 (f : ambient F) = 0 := by
  refine ⟨?_, eq_X_mul w hw f⟩
  rintro ⟨g, rfl⟩
  change entry 0 (Disc.X * g.val) = 0
  rw [mul_comm, entry_zero_mul_X]

theorem pow_X_dvd_iff (n : ℕ) (f : Ring w hw) :
    discX w hw ^ n ∣ f ↔ ∀ j < n, entry j (f : ambient F) = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    constructor
    · rintro ⟨g,rfl⟩ j hj
      rw [mul_assoc, mul_comm (discX w hw)]
      change entry j ((discX w hw ^ n * g : Ring w hw).val * Disc.X) = 0
      cases j with
      | zero => rw [entry_zero_mul_X]
      | succ j =>
        rw [entry_mul_X]
        exact (ih _).mp (dvd_mul_right _ _) _ (Nat.lt_of_succ_lt_succ hj)
    · intro h
      obtain ⟨g,rfl⟩ := eq_X_mul w hw f (h 0 (Nat.succ_pos _))
      apply mul_dvd_mul_left
      apply (ih g).mpr
      intro j hj
      have e := h (j+1) (Nat.succ_lt_succ hj)
      rw [mul_comm] at e
      change entry (j+1) (g.val * Disc.X) = 0 at e
      rwa [entry_mul_X] at e

theorem ker_evaluate :
    RingHom.ker (evaluate w hw) = Ideal.span {discX w hw} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]
  exact map_eq_zero_iff restrictB (ev_inj a_le_b le_rfl)

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

local instance : NontriviallyNormedField (Fibre F b) := field irrational_b

/-- The support at the outer Gauss point of the zero section is precisely
the principal ideal generated by the disc variable. -/
theorem support_X {Ap : Subring (Ring w hw)} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) :
    (point hAp (evaluate w hw) (evaluate_cont w hw)).val.supp =
      Ideal.span {discX w hw} := by
  rw [← ker_evaluate]
  unfold point
  dsimp only
  rw [supp_comap, supp_eq_valuation_supp]
  ext f
  rw [Ideal.mem_comap, Valuation.mem_supp_iff, RingHom.mem_ker]
  exact map_eq_zero _

/-- The horizontal ring is separated for the powers of the coordinate. -/
theorem eq_zero_of_pow_X_dvd (f : Ring w hw) (h : ∀ n : ℕ, discX w hw ^ n ∣ f) :
    f = 0 := by
  apply Subtype.ext
  change f.val = (0 : ambient F)
  apply Disc.ext
  intro n
  rw [map_zero]
  exact (pow_X_dvd_iff w hw (n+1) f).mp (h _) n (Nat.lt_succ_self n)

theorem prime_lt_X {P : Ideal (Ring w hw)} [hP : P.IsPrime]
    (hlt : P < Ideal.span {discX w hw}) : P = ⊥ := by
  have hn : discX w hw ∉ P :=
    fun h ↦ hlt.not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  refine eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr ?_
  apply eq_zero_of_pow_X_dvd w hw
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp (hlt.le hf)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih _ ((hP.mem_or_mem hf).resolve_left hn))

/-- The support has height one even before proving noetherianity. -/
theorem height_X : (Ideal.span {discX w hw}).height = 1 := by
  let := domain w hw
  have : (Ideal.span {discX w hw}).IsPrime := by
    rw [← ker_evaluate]
    exact RingHom.ker_isPrime _
  apply le_antisymm
  · apply (Ideal.height_le_iff (n := 1)).mpr
    intro P hP hlt
    rw [prime_lt_X w hw hlt, Ideal.height_eq_zero_iff_eq_bot.mpr rfl]
    simp
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot,
      Ideal.span_singleton_eq_bot]
    exact discX_ne_zero w hw

end ScottishThirty.Deformation
end
