module

public import LocalPerfectoid.Questions.Q30.Restricted
public import LocalPerfectoid.Questions.Q30.Noetherian

/-!
# Principal quotient reduction for the interval graph with Tate variables

Slice each restricted coefficient family in the finitely many free coordinates.
The slice maps are contractions, so each resulting family is restricted. Thus
the square-free expansion and the finite retract argument persist with any
finite number of Tate variables.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Graph.Interval
open Patching.Restricted TauCeti.Huber Filter Topology

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    {G : Tests R} {F : Finset ℕ} {n : ℕ}

theorem part_le (x : ring G F) (J : Finset ℕ) (hJ : J ⊆ F) :
    ‖part x J hJ‖ ≤ ‖x‖ := by
  apply bound (vec (part x J hJ))
  intro s
  change ‖if Disjoint s F then Ambient.coeff x.val (s ∪ J) else 0‖ ≤ ‖x‖
  split
  · exact Ambient.coeff_le x.val _
  rw [norm_zero]
  exact norm_nonneg _

theorem continuous_embed (G : Tests R) (F : Finset ℕ) : Continuous (embed G F) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact le_rfl

theorem continuous_retract (G : Tests R) (F : Finset ℕ) : Continuous (retract G F) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul]
    exact part_le x ∅ (Finset.empty_subset _)

def seriesEmbed (G : Tests R) (F : Finset ℕ) (n : ℕ) :
    Series n (RingOf (mute G F)) →+* Series n ↥(ring G F) :=
  Patching.Restricted.map n (embed G F) (continuous_embed G F)

def seriesRetract (G : Tests R) (F : Finset ℕ) (n : ℕ) :
    Series n ↥(ring G F) →+* Series n (RingOf (mute G F)) :=
  Patching.Restricted.map n (retract G F) (continuous_retract G F)

theorem seriesRetract_embed (x : Series n (RingOf (mute G F))) :
    seriesRetract G F n (seriesEmbed G F n x) = x :=
  Patching.Restricted.ext fun i ↦ retract_embed (entry x i)

/-- Taking a fixed subset of the free indices preserves null families. -/
def seriesPart (x : Series n ↥(ring G F)) (J : F.powerset) :
    Series n (RingOf (mute G F)) :=
  ofCoeff (fun i ↦ part (entry x i) J (Finset.mem_powerset.mp J.property))
    (squeeze_zero_norm (fun i ↦ part_le (entry x i) _ _) (by simpa using (null x).norm))

def seriesEpsilon (G : Tests R) (F : Finset ℕ) (n : ℕ) (J : F.powerset) :
    Series n ↥(ring G F) :=
  algebraMap ↥(ring G F) (Series n ↥(ring G F)) (epsilon G F J)

theorem series_expansion (x : Series n ↥(ring G F)) :
    ∑ J : F.powerset, seriesEpsilon G F n J * seriesEmbed G F n (seriesPart x J) = x := by
  apply Patching.Restricted.ext
  intro i
  unfold entry seriesEpsilon
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  simp only [Subring.coe_mul, coe_algebraMap_restrictedMvPowerSeriesSubring,
    ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C_mul]
  exact expansion (entry x i)

/-- The extension adding the free graph coordinates remains finite on
restricted series. No noetherianity is used in this step. -/
theorem seriesEmbed_finite (G : Tests R) (F : Finset ℕ) (n : ℕ) :
    (seriesEmbed G F n).Finite := by
  let := (seriesEmbed G F n).toAlgebra
  apply Module.Finite.of_fg_top
  refine Submodule.fg_def.mpr
    ⟨Set.range (seriesEpsilon G F n), Set.finite_range _, ?_⟩
  apply top_unique
  intro x _
  rw [← series_expansion x]
  refine Submodule.sum_mem _ fun J _ ↦ ?_
  rw [mul_comm]
  exact Submodule.smul_mem _ (seriesPart x J) (Submodule.subset_span (Set.mem_range_self J))

/-- It suffices to test principal quotients whose generator has some
nonzero empty component among its restricted coefficients. -/
theorem series_noetherian_of_principal (G : Tests R) (F : Finset ℕ) (n : ℕ)
    (h : ∀ g : Series n ↥(ring G F),
      (∃ i, Ambient.coeff (MvPowerSeries.coeff i g.val).val ∅ ≠ 0) →
      IsNoetherianRing (Series n ↥(ring G F) ⧸ Ideal.span {g})) :
    IsNoetherianRing (Series n ↥(ring G F)) := by
  let := (seriesEmbed G F n).toAlgebra
  have : Module.Finite (Series n (RingOf (mute G F))) (Series n ↥(ring G F)) :=
    seriesEmbed_finite G F n
  let f : Series n ↥(ring G F) →ₐ[Series n (RingOf (mute G F))] Series n (RingOf (mute G F)) :=
    { seriesRetract G F n with commutes' := seriesRetract_embed }
  apply Patching.noetherian_of_retract f
  intro g hg
  apply h (seriesEmbed G F n g)
  by_contra! hs
  apply hg
  apply Patching.Restricted.ext
  intro i
  apply scalar_inj
  rw [show entry (0 : Series n (RingOf (mute G F))) i = 0 from
    map_zero (MvPowerSeries.coeff i), map_zero]
  exact hs i

end ScottishThirty.Graph.Interval

namespace ScottishThirty.Patching.Restricted
open TauCeti.Huber

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

/-- The base case uses the constant series map. -/
theorem noetherian_zero [IsNoetherianRing R] : IsNoetherianRing (Series 0 R) := by
  apply isNoetherianRing_of_surjective _ _ (algebraMap R (Series 0 R))
  intro x
  refine ⟨entry x 0, Patching.Restricted.ext fun i ↦ ?_⟩
  have hi : i = 0 := by
    ext j
    exact Fin.elim0 j
  subst i
  unfold entry
  rw [coe_algebraMap_restrictedMvPowerSeriesSubring, ← MvPowerSeries.c_eq_algebraMap,
    MvPowerSeries.coeff_C]
  simp

/-- For a complete ultrametric ring the completed restricted algebras in
strong noetherianity are ring equivalent to these null families. -/
theorem strongly_iff_series [CompleteSpace R] : IsStronglyNoetherian R ↔
    ∀ n : ℕ, IsNoetherianRing (Series n R) := by
  let e (n : ℕ) : restrictedMvPowerSeriesCompletion n R ≃+* Series n R :=
    restrictedMvPowerSeriesCompletionGaussEquiv.trans gaussEquiv.symm
  constructor
  · intro h n
    exact isNoetherianRing_of_ringEquiv _ (e n)
  intro h
  exact ⟨fun n ↦ isNoetherianRing_of_ringEquiv _ (e n).symm⟩

end ScottishThirty.Patching.Restricted

namespace ScottishThirty.Annulus
open Graph Patching.Restricted TauCeti.Huber Radii

/-- Identify the global graph with the full interval, then identify the actual
Huber completions with the ring of restricted series on this interval. -/
theorem strongly_iff_global_series {F : Type} [Field F] :
    IsStronglyNoetherian (A F) ↔
      ∀ n : ℕ, IsNoetherianRing
        (Series n ↥(piece F a_le_b ((a_lt_s 0).trans (s_lt_b 0)))) := by
  rw [global_piece, ← strongly_iff_series]
  apply isStronglyNoetherian_congr (Interval.globalEquiv (tests F))
  · exact AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact le_rfl
  · exact AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by rw [one_mul]; exact le_rfl

end ScottishThirty.Annulus
end
