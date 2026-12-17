module

public import LocalPerfectoid.Questions.Q30.RangeChart
public import LocalPerfectoid.Questions.Q30.RangeCommute

/-!
# Recovering the original uniform domain

The threshold equations already force a bound on the root degree of
each coefficient. The derivative at a threshold also extends to the
inner part of the annulus, so that testing all smaller radii adds no
condition to the original definition.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc UniformSpace
variable {F : Type} [Field F] {t : ℝ}

abbrev global (F : Type) [Field F] := horizontal (Paired.weights (F := F)) Paired.weights_le

theorem root_threshold (i : ℕ) (x : Base F) :
    rootOp (s i) i (restrictS i x) = partialS i x := by
  rw [rootOp_ev]
  exact ev_rootPartial _ _ _ _

theorem low_ev (hl : a ≤ t) (hr : t ≤ b) (n : ℕ) (x : Base F) :
    Low (rootOp t) n (ev hl hr x) ↔ Low rootPartial n x :=
  low_map _ (ev_inj hl hr) (rootOp_ev hl hr) n x

theorem global_low {x : ambient F} (hx : x ∈ global F) (n : ℕ) :
    Low rootPartial (n + 1) (entry n x) := by
  induction n with
  | zero =>
    rw [Low]
    intro i
    change rootPartial i (entry 0 x) = 0
    apply ev_inj (a_lt_s i).le (s_lt_b i).le
    rw [ev_rootPartial, map_zero]
    exact (hx i).2.1
  | succ n ih =>
    rw [Low]
    intro i
    apply (low_ev (a_lt_s i).le (s_lt_b i).le _ _).mp
    rw [ev_rootPartial]
    change Low _ _ (partialS i (entry (n + 1) x))
    rw [(hx i).2.2 n, ← δ_threshold]
    have h := (low_ev (a_lt_s i).le (s_lt_b i).le _ _).mpr ih
    have hπ : Low (rootOp (s i)) 1 (restrictS i (π : Base F)) := by
      rw [Low]
      intro j
      rw [π, restrictS, ev_term, rootOp_mono]
      exact low_zero _ _
    have hd := Low.op (commute i le_rfl) h
    simpa only [zero_add] using low_mul (rootOp_rule (s i)) hπ hd

theorem inner_cont (F : Type) [Field F] (i : ℕ) :
    Continuous (dPoly (diff a (s i) i) : Poly (Residue F) a b →+ SectionRing F a (s i)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul]
    exact dPoly_interval _ le_rfl (a_lt_s i).le (s_lt_b i).le
      (diff_interval (a_lt_s i).le le_rfl) x

def innerDiff (i : ℕ) : Base F →+ SectionRing F a (s i) :=
  (dPoly (diff a (s i) i)).extension (inner_cont F i)

theorem inner_ev (i : ℕ) (hl : a ≤ t) (hi : t ≤ s i) (x : Base F) :
    ev hl hi (innerDiff i x) = δ i hi (ev hl (hi.trans (s_lt_b i).le) x) := by
  rw [δ, op_ev]
  have hc : Continuous (innerDiff (F := F) i) := AddMonoidHom.continuous_extension _ _
  refine Completion.induction_on x (isClosed_eq ((ev_cont hl hi).comp hc) (D_cont ..)) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz => rw [Completion.coe_add, map_add, map_add, map_add, hy, hz]
  | hm e v =>
    change ev hl hi (innerDiff i (term e v)) = D _ _ _ _ (term e v)
    have he : innerDiff i (term e v : Base F) = term e 1 * diff a (s i) i v :=
      (AddMonoidHom.extension_coe _ (inner_cont F i) _).trans
        (dPoly_mono (diff a (s i) i) e v)
    rw [he, map_mul, ev_term, ev_diff, D_term]

theorem global_along {x : ambient F} (hx : x ∈ global F)
    (hl : a ≤ t) (hr : t ≤ b) (i : ℕ) (hi : t ≤ s i) :
    Along (rootOp t i) (δ i hi) (term (1, 0) 1) (atRadius hl hr x) := by
  have h0 : rootPartial i (entry 0 x) = 0 := by
    apply ev_inj (a_lt_s i).le (s_lt_b i).le
    rw [ev_rootPartial, map_zero]
    exact (hx i).2.1
  constructor
  · rw [atRadius, rootOp_ev, h0, map_zero]
  intro n
  have he : Annulus.res le_rfl (a_lt_s i).le (s_lt_b i).le (rootPartial i (entry (n + 1) x)) =
      term (1, 0) 1 * innerDiff i (entry n x) := by
    apply ev_inj (a_lt_s i).le le_rfl
    rw [ev_res, ev_rootPartial, map_mul, ev_term, inner_ev, δ_threshold]
    have he := (hx i).2.2 n
    rw [π, restrictS, ev_term] at he
    exact he
  have h := congrArg (ev hl hi) he
  rw [ev_res, map_mul, ev_term, inner_ev] at h
  rw [atRadius, rootOp_ev, atRadius]
  exact h

theorem test_global {x : ambient F} (hx : x ∈ global F) (hl : a ≤ t) (hr : t ≤ b) :
    Test t (atRadius hl hr x) :=
  ⟨fun n ↦ (low_ev hl hr _ _).mpr (global_low hx n), global_along hx hl hr⟩

theorem chart_global (F : Type) [Field F] : chart F a b = global F := by
  ext x
  constructor
  · intro hx i
    obtain ⟨h, h'⟩ := (hx (s i) (a_lt_s i).le (s_lt_b i).le).2 i le_rfl
    change rootOp (s i) i (restrictS i (entry 0 x)) = 0 at h
    rw [root_threshold] at h
    refine ⟨(partialB_zero_iff i _).mpr h, h, fun n ↦ ?_⟩
    have e := h' n
    change rootOp (s i) i (restrictS i (entry (n + 1) x)) =
      term (1, 0) 1 * δ i le_rfl (restrictS i (entry n x)) at e
    rw [root_threshold, δ_threshold] at e
    rw [π, restrictS, ev_term]
    exact e
  intro hx _ hl hr
  exact test_global hx hl hr

end ScottishThirty.Deformation.Range
end
