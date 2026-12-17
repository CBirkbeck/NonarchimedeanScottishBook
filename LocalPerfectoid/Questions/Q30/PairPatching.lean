module

public import LocalPerfectoid.Questions.Q30.PairGlobal

/-!
# Rational cuts for the uniform example

The cut is exact on the actual chart rings with any finite number of
Tate variables. Both restrictions to the overlap are dense and satisfy
the endpoint test. Principal quotients therefore patch using only
noetherianity on the two side quotients and on the overlap.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Annulus.Paired Radii PairedLift Patching Filter Topology
variable {F : Type} [Field F] [CharP F 2] [PerfectRing F 2] {l r t : ℝ}

theorem dense_fixed (S : Shifts t) (ha : a ≤ t) (hb : t ≤ b)
    (x : Piece F t t) (hx : x ∈ fixed F t) :
    x ∈ closure (Set.range (restrict ha le_rfl hb)) := by
  let f := restrict (F := F) ha le_rfl hb
  have step (n : ℕ) : ∃ y : Piece F a b, x - f y ∈ fixed F t ∧
      ‖x - f y‖ ≤ rate S F ^ n * ‖x‖ := by
    induction n with
    | zero => exact ⟨0, by simpa, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz, he⟩ := ih
      obtain ⟨w, hw, he'⟩ := global_step S ha hb (x - f z) hz
      refine ⟨z + w, ?_, ?_⟩
      · rw [f.map_add z w, ← sub_sub]
        exact (fixed F t).sub_mem hz hw
      rw [f.map_add z w, ← sub_sub, pow_succ', mul_assoc]
      exact he'.trans (mul_le_mul_of_nonneg_left he (rate_pos S F).le)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (rate_pos S F).le (rate_lt S F)).mul_const ‖x‖
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, _, hy⟩ := step n
  exact ⟨f y, ⟨y, rfl⟩, by rw [dist_eq_norm]; exact hy.trans_lt hn⟩

theorem dense_global (S : Shifts t) (ha : a ≤ t) (hb : t < b) :
    DenseRange (restrict (F := F) ha le_rfl hb.le) := by
  let f := restrict (F := F) ha le_rfl hb.le
  let H := f.range.topologicalClosure
  intro x
  change x ∈ H
  exact free_induction ha hb (· ∈ H)
    (fun y hy ↦ dense_fixed S ha hb.le y ((fixed_iff _).mpr hy))
    (fun _ _ ↦ H.add_mem)
    (fun z _ hy ↦ H.mul_mem (f.range.le_topologicalClosure ⟨z, rfl⟩) hy) x

theorem dense_at (S : Shifts t) (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r)
    (hb : r ≤ b) (ht : t < b) : DenseRange (restrict (F := F) hl le_rfl hr) := by
  apply DenseRange.of_comp (g := restrict (F := F) ha (hl.trans hr) hb)
  rw [show (restrict hl le_rfl hr ∘ restrict (F := F) ha (hl.trans hr) hb) =
    restrict (F := F) (ha.trans hl) le_rfl ht.le from funext (restrict_twice _ _ _ _ _ _)]
  exact dense_global S _ ht

theorem rational_endpoints (n : ℕ) (ha : a ≤ l) (hb : r ≤ b)
    (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    (Endpoint (restrict (F := F) hl.le le_rfl le_rfl) ∧
      Endpoint (shrink (F := F) n hl.le le_rfl le_rfl)) ∧
    (Endpoint (restrict (F := F) le_rfl le_rfl hr.le) ∧
      Endpoint (shrink (F := F) n le_rfl le_rfl hr.le)) := by
  obtain ⟨S⟩ := shifts q (hr.trans_le hb)
  exact ⟨left_endpoint n q hl (dense_at S ha hl.le le_rfl (hr.le.trans hb) (hr.trans_le hb)),
    right_endpoint n q hr (dense_at S (ha.trans hl.le) le_rfl hr.le hb (hr.trans_le hb))⟩

theorem vars_cut (n : ℕ) (ha : a ≤ l) (hb : r ≤ b) (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    Cut (shrink (F := F) n le_rfl hl.le hr.le) (shrink n hl.le hr.le le_rfl)
      (shrink n hl.le le_rfl le_rfl) (shrink n le_rfl le_rfl hr.le) := by
  let := scalarAlg F ha hl.le (hr.le.trans hb)
  let := scalarAlg F (ha.trans hl.le) hr.le hb
  let := scalarAlg F (ha.trans hl.le) le_rfl (hr.le.trans hb)
  obtain ⟨⟨hp, _⟩, hq, _⟩ := rational_endpoints (F := F) n ha hb q hl hr
  exact Restricted.gauss_cut n
    (restrictAlg F ha hl.le le_rfl le_rfl (hr.le.trans hb))
    (restrictAlg F (ha.trans hl.le) le_rfl le_rfl hr.le hb)
    (rational_cut ha hb q hl hr) (restrict_cont ..) (restrict_cont ..)
    (isometry hl.le hr.le) hp hq

theorem patch_quotient (n : ℕ) (ha : a ≤ l) (hb : r ≤ b)
    (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r)
    [IsNoetherianRing (WithVars F q q n)] (g : WithVars F l r n)
    (h₁ : IsNoetherianRing (WithVars F l q n ⧸ Ideal.span {shrink n le_rfl hl.le hr.le g}))
    (h₂ : IsNoetherianRing (WithVars F q r n ⧸ Ideal.span {shrink n hl.le hr.le le_rfl g})) :
    IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {g}) := by
  obtain ⟨⟨hp, _⟩, hq, _⟩ := rational_endpoints (F := F) n ha hb q hl hr
  exact patch n ha hb q hl hr hp.dense hq.dense (rational_cut ha hb q hl hr).diff g h₁ h₂

end ScottishThirty.Deformation.Range
end
