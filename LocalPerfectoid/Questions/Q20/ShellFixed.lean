module
public import LocalPerfectoid.Questions.Q20.ShellGlobal
public import Mathlib.RingTheory.Invariant.Basic

/-! # Fixed rings on compatible shells with a prescribed boundary -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology Function

variable {A Z P W : Type} [NormedCommRing A] [NormedCommRing Z]
    [NormedCommRing P] [NormedCommRing W] [Algebra A P] [Algebra Z W]
    {E F H : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    [∀ i, NormedCommRing (H i)] [∀ i, Algebra (E i) (H i)]
    {a : ∀ i, A →+* E i} {z : A →+* Z} {b : ∀ i, P →+* H i} {w : P →+* W}

/-- Compare a base and a candidate target by their shell and boundary
restrictions. The base norms of the shells are unchanged in the target. -/
structure Projection (a : ∀ i, A →+* E i) (z : A →+* Z)
    (b : ∀ i, P →+* H i) (w : P →+* W) : Prop where
  base : DetectsNorm a z
  target : DetectsNorm b w
  shell : ∀ i x, b i (algebraMap A P x) = algebraMap (E i) (H i) (a i x)
  boundary : ∀ x, w (algebraMap A P x) = algebraMap Z W (z x)
  norm : ∀ i x, ‖algebraMap (E i) (H i) x‖ = ‖x‖

/-- If the closed-fibre extension is also isometric, then the global
extension is isometric. -/
theorem Projection.isometry (T : Projection a z b w)
    (hw : ∀ x, ‖algebraMap Z W x‖ = ‖x‖) : Isometry (algebraMap A P) := by
  have he (x : A) (r : ℝ) : ‖algebraMap A P x‖ ≤ r ↔ ‖x‖ ≤ r := by
    rw [T.target, T.base, T.boundary, hw]
    simp only [T.shell, T.norm]
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact le_antisymm ((he _ _).mpr le_rfl) ((he _ _).mp le_rfl)

variable {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i} {M : ℝ}
    [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]

/-- After choosing a boundary lift, the discrepancy is a matching family of
base sections tending to zero. Its global extension corrects that lift. -/
theorem Projection.lift (T : Projection a z b w) (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (decay : ∀ y : P, w y = 0 → Tendsto (fun i ↦ ‖b i y‖) atTop (𝓝 0))
    (matchBase : ∀ (y : P) (u : ∀ i, E i), (∀ i, b i y = algebraMap (E i) (H i) (u i)) →
      ∀ i, L i (u i) = R i (u (i + 1)))
    (x : P) (hx : ∀ i, b i x ∈ Set.range (algebraMap (E i) (H i)))
    (hz : ∃ c : A, w x = algebraMap Z W (z c)) : x ∈ Set.range (algebraMap A P) := by
  obtain ⟨c, hc⟩ := hz
  choose v hv using hx
  let y := x - algebraMap A P c
  let u (i) := v i - a i c
  have hy : w y = 0 := by rw [show y = _ from rfl, map_sub, hc, T.boundary, sub_self]
  have hu (i) : b i y = algebraMap (E i) (H i) (u i) := by
    change b i (x - algebraMap A P c) = algebraMap (E i) (H i) (v i - a i c)
    rw [map_sub, map_sub, T.shell, hv]
  have ht : Tendsto (fun i ↦ ‖u i‖) atTop (𝓝 0) :=
    (decay y hy).congr (fun i ↦ by rw [hu, T.norm])
  obtain ⟨d, ⟨hd, hd'⟩, _⟩ := D.glue_zero hm T.base u (matchBase y u hu) ht
  have he : algebraMap A P d = y := by
    apply T.target.ext
    · rw [T.boundary, hd, map_zero, hy]
    · intro i
      rw [T.shell, hd', hu]
  exact ⟨d + c, by rw [map_add, he]; exact sub_add_cancel _ _⟩

variable {G : Type} [Group G] [MulSemiringAction G P] [MulSemiringAction G W]
    [∀ i, MulSemiringAction G (H i)] [∀ i, Algebra.IsInvariant (E i) (H i) G]
    [Algebra.IsInvariant Z W G]

/-- Fixed-ring descent for a shell target. The hypotheses on the overlap
are only injectivity and commutation with the two restriction maps.
There is no division by the group order. -/
theorem Projection.invariant (T : Projection a z b w) (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (hz : Surjective z)
    (decay : ∀ y : P, w y = 0 → Tendsto (fun i ↦ ‖b i y‖) atTop (𝓝 0))
    (hb : ∀ i (g : G) x, b i (g • x) = g • b i x)
    (hw : ∀ (g : G) x, w (g • x) = g • w x)
    {J : ℕ → Type} [∀ i, CommRing (J i)]
    (s : ∀ i, F i →+* J i) (hs : ∀ i, Injective (s i))
    (l : ∀ i, H i →+* J i) (r : ∀ i, H (i + 1) →+* J i)
    (hl : ∀ i x, l i (algebraMap (E i) (H i) x) = s i (L i x))
    (hr : ∀ i x, r i (algebraMap (E (i + 1)) (H (i + 1)) x) = s i (R i x))
    (he : ∀ x i, l i (b i x) = r i (b (i + 1) x)) :
    Algebra.IsInvariant A P G := by
  constructor
  intro x hx
  apply T.lift D hm decay
  · intro y u hu i
    apply hs i
    rw [← hl, ← hr, ← hu, ← hu, he]
  · intro i
    exact Algebra.IsInvariant.isInvariant (A := E i) (G := G) _ fun g ↦ by rw [← hb, hx]
  · obtain ⟨u, hu⟩ := Algebra.IsInvariant.isInvariant (A := Z) (G := G) (w x)
      (fun g ↦ by rw [← hw, hx])
    obtain ⟨c, rfl⟩ := hz u
    exact ⟨c, hu.symm⟩

end ScottishTwenty.Shell
end
