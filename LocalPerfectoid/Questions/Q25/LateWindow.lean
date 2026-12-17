module
public import LocalPerfectoid.Questions.Q18.PlusTrace
public import LocalPerfectoid.Questions.Q25.WindowCriterion

/-! # Perfectoid charts without a parameter on the initial affinoid -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

section Chart

variable (F : X ⟶ X) (V : Opens X) (a : ℕ → AffineOpen X)
    (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V})

local notation "P" => (fun i ↦ AffineOpen.S (a i))
local notation "φ" => windowStep F V a ha
local notation "τ" => OpensTower.σ P φ
local notation "κ" => OpensTower.cont P φ
local notation "δ" => OpensTower.plus P φ

def latePower (p : ℕ) : Prop := ScottishEighteen.PowerTest (A := fun i ↦ (a i).B) P τ p

def lateTrace (p : ℕ) : Prop := ScottishEighteen.TraceCriterion p (fun i ↦ (a i).B) τ

variable (p : ℕ) [Fact p.Prime]

theorem chart_iff_latePower (n : ℕ) :
    ChartOn F p V n ↔ latePower F V a ha p := by
  obtain ⟨v, hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := (a 0).B)
  rw [chart_on_iff]
  refine Iff.trans ⟨completion_of_chart F V a ha hv p, fun _ ↦ chart_of_completion F V a ha hv p⟩ ?_
  exact ScottishEighteen.perfectoid_iff_powerTest P τ κ δ hv p

theorem latePower_iff_trace :
    latePower F V a ha p ↔ lateTrace F V a ha p := by
  obtain ⟨v, hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := (a 0).B)
  exact (ScottishEighteen.perfectoid_iff_powerTest P τ κ δ hv p).symm.trans
    (ScottishEighteen.perfectoid_iff_original P τ κ δ hv p)

end Chart

/-- The power congruences use a parameter at some finite level. -/
def LateWindow (F : X ⟶ X) (p : ℕ) (V : Opens X) : Prop :=
  ∃ (a : ℕ → AffineOpen X)
    (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V}),
    latePower F V a ha p

theorem LateWindow.affine {V : Opens X} (h : LateWindow F p V) : AffinePreimages F V := by
  obtain ⟨a, ha, -⟩ := h
  exact (affine_preimages_iff F V).mpr ⟨a, ha⟩

def LateTest (F : X ⟶ X) (p : ℕ) : Prop :=
  ∀ z : Paths F.base, ∃ (n : ℕ) (V : Opens X), z.val n ∈ V ∧ LateWindow F p V

variable (p : ℕ) [Fact p.Prime]

theorem LateWindow.chart {V : Opens X} (h : LateWindow F p V) (n : ℕ) : ChartOn F p V n := by
  obtain ⟨a, ha, hr⟩ := h
  exact (chart_iff_latePower F V a ha p n).mpr hr

theorem late_of_chart
    {V : Opens X} (hV : AffinePreimages F V) (n : ℕ) (h : ChartOn F p V n) :
    LateWindow F p V := by
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  exact ⟨a, ha, (chart_iff_latePower F V a ha p n).mp h⟩

/-- Sufficiency needs no global assumption about preservation of affinoids. -/
theorem LateTest.exists_tilde (hX : isSheafy X) (ha : HasAffineCharts X) (h : LateTest F p) :
    ∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y := by
  apply perfect_tilde_of_local p hX ha
  intro z
  obtain ⟨n, V, hz, hV⟩ := h z
  obtain ⟨c, hc⟩ := hV.chart p n
  exact ⟨c, hc.symm ▸ (show z ∈ {t : Paths F.base | t.val n ∈ V} from hz)⟩

/-- At every sufficiently late stage one can choose a good window, as
small on paths as desired. -/
theorem late_eventually {Y : PreAdicSpace.{0}} (T : PathCone F Y)
    (hX : isSheafy X) (hf : TowerCover F)
    (ht : TildeCover T) (hY : IsPerfectoidSpace p Y)
    (z : Paths F.base) (O : Opens (Paths F.base)) (ho : z ∈ O) :
    ∃ m, ∀ n ≥ m, ∃ V : Opens X, z.val n ∈ V ∧
      {t : Paths F.base | t.val n ∈ V} ⊆ (O : Set _) ∧ LateWindow F p V := by
  obtain ⟨V, hz, hV⟩ := hf (z.val 0)
  obtain ⟨a, ha'⟩ := (affine_preimages_iff F V).mp hV
  obtain ⟨m, hm⟩ := window_eventually p hX (local_basis_of_tilde p T hX ht hY)
    V z hz O ho
  refine ⟨m, fun n hn ↦ ?_⟩
  obtain ⟨U, hU, c, hc, hO, hr⟩ := hm n hn _ (a n).S (a n).Q (a n).hQ (a n).j (ha' n)
  obtain ⟨W, hW, hW'⟩ := rational_preimages F V hV n (a n) (ha' n) U hU
  have he : Set.range c.u = {t | t.val n ∈ W} := by
    rw [← hW] at hr
    exact hr
  refine ⟨W, ?_, he ▸ hO, late_of_chart p hW' n ⟨c, he⟩⟩
  rw [he] at hc
  exact hc

theorem late_iff (hX : isSheafy X)
    (hf : TowerCover F) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      LateTest F p := by
  refine ⟨?_, LateTest.exists_tilde p hX hf.affine⟩
  rintro ⟨Y, T, ht, hY⟩ z
  obtain ⟨m, hm⟩ := late_eventually p T hX hf ht hY z ⊤ (Opens.mem_top _)
  obtain ⟨V, hz, _, hV⟩ := hm m le_rfl
  exact ⟨m, V, hz, hV⟩

end ScottishTwentyFive.Eventual.Rigid
end
