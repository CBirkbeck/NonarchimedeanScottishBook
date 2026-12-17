module
public import LocalPerfectoid.Questions.Q25.WindowRoots
public import LocalPerfectoid.Questions.Q25.TowerCover
public import LocalPerfectoid.Questions.Q25.RationalTower
public import LocalPerfectoid.Questions.Q25.Window
public import LocalPerfectoid.Questions.Q25.AffineTower
public import LocalPerfectoid.Questions.Q25.Parameters

/-! # A finite-stage criterion with no limit data -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

/-- The test uses the affinoid inverse images inside X, their plus rings
and restriction homomorphisms. No ring or space at infinity enters it. -/
def GoodWindow (F : X ⟶ X) (p : ℕ) (V : Opens X) : Prop :=
  ∃ (a : ℕ → AffineOpen X)
    (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V})
    (v : (a 0).B), IsPseudoUniformizer v ∧
      (∃ d ∈ (a 0).S.plus, (p : (a 0).B) = v ^ p * d) ∧ WindowRoots F V a ha v p

def WindowTest (F : X ⟶ X) (p : ℕ) : Prop :=
  ∀ z : Paths F.base, ∃ (n : ℕ) (V : Opens X), z.val n ∈ V ∧ GoodWindow F p V

variable (p : ℕ) [Fact p.Prime]

theorem GoodWindow.chart {V : Opens X} (h : GoodWindow F p V) (n : ℕ) : ChartOn F p V n := by
  obtain ⟨a, ha, v, hv, hd, hr⟩ := h
  exact (chart_iff_finite F V a ha hv p hd n).mpr hr

theorem good_of_chart (hp : HasParameters X p)
    {V : Opens X} (hV : AffinePreimages F V) (n : ℕ) (h : ChartOn F p V n) :
    GoodWindow F p V := by
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  obtain ⟨v, hv, hd⟩ := hp (a 0)
  exact ⟨a, ha, v, hv, hd, (chart_iff_finite F V a ha hv p hd n).mp h⟩

/-- Sufficiency needs no global assumption about preservation of affinoids. -/
theorem WindowTest.exists_tilde (hX : isSheafy X) (ha : HasAffineCharts X) (h : WindowTest F p) :
    ∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y := by
  apply perfect_tilde_of_local p hX ha
  intro z
  obtain ⟨n, V, hz, hV⟩ := h z
  obtain ⟨c, hc⟩ := hV.chart p n
  exact ⟨c, hc.symm ▸ (show z ∈ {t : Paths F.base | t.val n ∈ V} from hz)⟩

/-- At every sufficiently late stage one can choose a good window, as
small on paths as desired. -/
theorem windows_eventually {Y : PreAdicSpace.{0}} (T : PathCone F Y)
    (hX : isSheafy X) (hp : HasParameters X p) (hf : TowerCover F)
    (ht : TildeCover T) (hY : IsPerfectoidSpace p Y)
    (z : Paths F.base) (O : Opens (Paths F.base)) (ho : z ∈ O) :
    ∃ m, ∀ n ≥ m, ∃ V : Opens X, z.val n ∈ V ∧
      {t : Paths F.base | t.val n ∈ V} ⊆ (O : Set _) ∧ GoodWindow F p V := by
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
  refine ⟨W, ?_, he ▸ hO, good_of_chart p hp hW' n ⟨c, he⟩⟩
  rw [he] at hc
  exact hc

theorem window_iff (hX : isSheafy X)
    (hp : HasParameters X p) (hf : TowerCover F) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      WindowTest F p := by
  refine ⟨?_, WindowTest.exists_tilde p hX hf.affine⟩
  rintro ⟨Y, T, ht, hY⟩ z
  obtain ⟨m, hm⟩ := windows_eventually p T hX hp hf ht hY z ⊤ (Opens.mem_top _)
  obtain ⟨V, hz, _, hV⟩ := hm m le_rfl
  exact ⟨m, V, hz, hV⟩

end ScottishTwentyFive.Eventual.Rigid
end
