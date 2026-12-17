module

public import LocalPerfectoid.Questions.Q25.AffinoidImages
public import LocalPerfectoid.Questions.Q25.PathUniversal

/-! # Dense affinoid windows on every perfectoid tilde-limit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y : PreAdicSpace.{0}} {F : X ⟶ X} (p : ℕ) [Fact p.Prime]
    (T : PathCone F Y) (hX : isSheafy X)
    (ht : TildeCover T) (hY : IsPerfectoidSpace p Y)

include hX ht hY

/-- Each independently constructed path chart is an actual open chart on
any perfectoid tilde-limit. Add this one chart to a covering family and
transport its open immersion by uniqueness over all finite stages. -/
theorem realize_on_model (ha : HasAffineCharts X) (c : PerfectPathChart F p) :
    ∃ w : c.A ⟶ Y, IsOpenImmersion w ∧ (∀ n, w ≫ T.level n = c.L n) ∧
      ∀ x, T.points (w.base x) = c.u x := by
  choose b hb using local_paths_of_tilde p T hX ht hY
  let C : Option (Paths F.base) → PerfectPathChart F p := (Option.elim · c b)
  obtain ⟨Z, W, w, hw, hZ, ho, he, -, -⟩ := realize_charts p hX ha C
    (fun z ↦ ⟨some z, hb z⟩)
  obtain ⟨e, hep, -⟩ := perfect_tilde_unique p W T hX ha hw ht hZ hY
  let j := w none ≫ e.hom
  have hi : IsOpenImmersion (w none) := ho none
  have hj (n : ℕ) : j ≫ T.level n = c.L n := by
    unfold j
    rw [Category.assoc, hep]
    exact he none n
  refine ⟨j, IsOpenImmersion.comp (w none) e.hom, hj, ?_⟩
  intro x
  apply Subtype.ext
  funext n
  rw [T.at_level, c.hl]
  exact congrArg (fun g ↦ g.base x) (hj n)

theorem chart_with_affinoid_density (hf : TowerCover F)
    (z : Paths F.base) (O : Opens (Paths F.base)) (ho : z ∈ O) :
    ∃ c : PerfectPathChart F p, z ∈ Set.range c.u ∧
      Set.range c.u ⊆ (O : Set _) ∧ Dense (⋃ i, affinoidImages (c.L i)) := by
  obtain ⟨V, hz, hV⟩ := hf (z.val 0)
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  obtain ⟨n, hn⟩ := window_eventually p hX (local_basis_of_tilde p T hX ht hY)
    V z hz O ho
  obtain ⟨U, hU, c, hc, hO, hr⟩ := hn n le_rfl _ (a n).S (a n).Q (a n).hQ (a n).j (ha n)
  obtain ⟨W, hW, hw⟩ := rational_preimages F V hV n (a n) (ha n) U hU
  rw [← hW] at hr
  exact ⟨c, hc, hO, c.affinoid_dense W hw n hr⟩

/-- The stronger affinoid density condition holds on a basis even if
the original approximation allowed arbitrary opens at finite levels. -/
theorem affinoid_density_basis (hf : TowerCover F) (y : Y) (O : Opens Y) (hy : y ∈ O) :
    ∃ a : AffineOpen Y, y ∈ a.U ∧ a.U ≤ O ∧ IsPerfectoidTateRing p a.B ∧
      Dense (⋃ i, affinoidImages (a.j ≫ T.level i)) := by
  let V : Opens (Paths F.base) := ⟨T.points.symm ⁻¹' (O : Set Y),
    O.isOpen.preimage T.points.symm.continuous⟩
  have hv : T.points y ∈ V := by
    change T.points.symm (T.points y) ∈ O
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨c, ⟨x, hx⟩, hV, hd⟩ := chart_with_affinoid_density p T hX ht hY hf (T.points y) V hv
  obtain ⟨w, hw, he, hg⟩ := realize_on_model p T hX ht hY hf.affine c
  let a : AffineOpen Y := {
    B := c.B, S := c.S, hS := c.hS, Q := c.Q, hQ := c.hQ,
    j := w, hj := hw}
  refine ⟨a, ⟨x, T.points.injective ((hg x).trans hx)⟩, ?_, c.perf, ?_⟩
  · rintro _ ⟨b, rfl⟩
    have h : T.points.symm (T.points (w.base b)) ∈ O := hV ⟨b, (hg b).symm⟩
    rwa [Homeomorph.symm_apply_apply] at h
  · change Dense (⋃ i, affinoidImages (w ≫ T.level i))
    simp_rw [he]
    exact hd

end ScottishTwentyFive.Eventual.Rigid
end
