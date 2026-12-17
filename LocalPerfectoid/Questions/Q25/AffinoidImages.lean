module

public import LocalPerfectoid.Questions.Q25.FiniteDynamics
public import LocalPerfectoid.Questions.Q25.AmbientCover
public import LocalPerfectoid.Questions.Q25.WindowDensity

/-! # Affinoid finite-level images for the Scholze–Weinstein density condition -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1500000

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

/-- Images of global functions on affinoid opens through which the
specified map factors. -/
def affinoidImages (g : Z ⟶ X) : Set (SpaceSections Z) :=
  {s | ∃ (a : AffineOpen X) (w : Z ⟶ a.A), w ≫ a.j = g ∧ s ∈ Set.range w.appTop}

theorem affinoidImages_subset (g : Z ⟶ X) : affinoidImages g ⊆ imageSections g := by
  rintro _ ⟨a,w,rfl,t,rfl⟩
  exact imageSections_of_open w a.j t

/-- The density condition with affinoid opens at finite levels, in
Scholze–Weinstein, Definition 2.4.1. The union consists of the images of
the individual rings in the sections of the given affinoid chart. -/
def AffinoidTildeCover (T : PathCone F Y) : Prop :=
  ∀ y : Y, ∃ a : AffineOpen Y, y ∈ a.U ∧
    Dense (⋃ i, affinoidImages (a.j ≫ T.level i))

theorem AffinoidTildeCover.tilde {T : PathCone F Y} (h : AffinoidTildeCover T) :
    TildeCover T := by
  intro y
  obtain ⟨a,hy,hd⟩ := h y
  exact ⟨a.B,a.ring,a.uniform,a.add,a.top,a.tate,a.complete,a.t2,a.S,a.hS,a.Q,a.hQ,
    a.j,a.hj,hy,hd.mono (Set.iUnion_mono fun i ↦ affinoidImages_subset _)⟩

/-- A single sequence of affinoids suffices. On a cylinder over V at
level n use all full inverse images of V, starting at level n. -/
theorem PerfectPathChart.dense_tail (c : PerfectPathChart F p)
    (V : Opens X) (a : ℕ → AffineOpen X)
    (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V})
    (n : ℕ) (hc : Set.range c.u = {t | t.val n ∈ V}) :
    ∃ w : ∀ i, c.A ⟶ (a i).A, (∀ i, w i ≫ (a i).j = c.L (i+n)) ∧
      Dense (⋃ i, Set.range (w i).appTop) := by
  induction n generalizing c with
  | zero => exact c.window_lifts V a ha hc
  | succ n ih =>
    apply ih c.later
    change Set.range (forgetFirst F ∘ c.u) = _
    ext z
    rw [Set.range_comp,hc,(forgetFirst F).image_eq_preimage_symm]
    change F.base (z.val (n+1)) ∈ V ↔ z.val n ∈ V
    rw [z.property]

theorem PerfectPathChart.affinoid_dense (c : PerfectPathChart F p)
    (V : Opens X) (hV : AffinePreimages F V)
    (n : ℕ) (hc : Set.range c.u = {t | t.val n ∈ V}) :
    Dense (⋃ i, affinoidImages (c.L i)) := by
  obtain ⟨a,ha⟩ := (affine_preimages_iff F V).mp hV
  obtain ⟨w,hw,hd⟩ := c.dense_tail V a ha n hc
  refine hd.mono (Set.iUnion_subset fun i ↦ ?_)
  exact Set.subset_iUnion_of_subset (i+n) fun _ he ↦ ⟨a i,w i,hw i,he⟩

end ScottishTwentyFive.Eventual.Rigid
end
