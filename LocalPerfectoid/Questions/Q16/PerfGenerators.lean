module
public import LocalPerfectoid.Questions.Q16.PerfSite

/-! # Generators of the perfectoid site -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory TauCeti TauCeti.PreAdicSpace.IsOpenImmersion TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {T : Space p} {J : GrothendieckTopology (Aff p)}

/-- A sieve containing an open cover. No affinoid condition on the
sources of the immersions is needed. -/
def OpenCover (S : Sieve T) : Prop :=
  ∀ x : T.adic.obj, ∃ (U : Space p) (i : U ⟶ T), S i ∧
    PreAdicSpace.IsOpenImmersion (show U.adic ⟶ T.adic from i).hom ∧
      x ∈ Set.range (show U.adic ⟶ T.adic from i).hom.base

theorem OpenCover.mem (hJ : proTopology p ≤ J) {S : Sieve T} (h : OpenCover S) :
    S ∈ topology J T := by
  intro X a
  apply hJ
  apply pro_local_cover
  intro x
  let f : X.space ⟶ T.adic := a
  obtain ⟨U, i, hi, ho, hx⟩ := h (f.hom.base x)
  let j : U.adic ⟶ T.adic := i
  let W : Opens X.space.obj := ⟨f.hom.base ⁻¹' Set.range j.hom.base,
    j.hom.isOpenEmbedding.isOpen_range.preimage f.hom.base.hom.continuous⟩
  refine ⟨W, hx, ?_⟩
  intro V g hg
  let k : V.space ⟶ T.adic := (Perf.forget p).map g ≫ f
  have hk : Set.range k.hom.base ⊆ Set.range j.hom.base := by
    rintro _ ⟨z, rfl⟩
    exact hg ⟨z, rfl⟩
  let b : V.space ⟶ U.adic := ObjectProperty.homMk (lift _ _ hk)
  have hb : b ≫ j = k := ObjectProperty.hom_ext _ (lift_fac _ _ hk)
  change S (show (affine p).obj V ⟶ T from k)
  rw [← hb]
  exact S.downward_closed hi (show (affine p).obj V ⟶ U from b)

/-- Containing all open covers and all given covers of affinoid
perfectoids suffices to generate the topology. -/
theorem least (K : GrothendieckTopology (Space p))
    (ho : ∀ ⦃T : Space p⦄ ⦃S : Sieve T⦄, OpenCover S → S ∈ K T)
    (hb : ∀ ⦃X : Aff p⦄ ⦃S : Sieve X⦄, S ∈ J X → S.functorPushforward (affine p) ∈ K _) :
    topology J ≤ K := by
  intro T S hS
  have ht : OpenCover (Sieve.coverByImage (affine p) T) := by
    intro x
    obtain ⟨X, i, hi, hx⟩ := T.cover x
    let j : (affine p).obj X ⟶ T := i
    exact ⟨_, j, Presieve.in_coverByImage (affine p) j, hi, hx⟩
  refine K.transitive (ho ht) _ ?_
  rintro U _ ⟨⟨X, u, v, rfl⟩⟩
  rw [Sieve.pullback_comp]
  refine K.pullback_stable _ (K.superset_covering ?_ (hb (hS X v)))
  rintro V _ ⟨Y, f, g, hf, rfl⟩
  exact (S.pullback v).downward_closed hf g

theorem generators (hJ : proTopology p ≤ J) (K : GrothendieckTopology (Space p)) :
    topology J ≤ K ↔
      (∀ ⦃T : Space p⦄ ⦃S : Sieve T⦄, OpenCover S → S ∈ K T) ∧
      (∀ ⦃X : Aff p⦄ ⦃S : Sieve X⦄, S ∈ J X → S.functorPushforward (affine p) ∈ K _) :=
  ⟨fun h ↦ ⟨fun _ _ hs ↦ h _ (hs.mem hJ), fun _ _ hs ↦ h _ ((push_iff J _).mpr hs)⟩,
   fun ⟨ho, hb⟩ ↦ least K ho hb⟩

theorem pro_generators (K : GrothendieckTopology (Space p)) :
    topology (proTopology p) ≤ K ↔
      (∀ ⦃T : Space p⦄ ⦃S : Sieve T⦄, OpenCover S → S ∈ K T) ∧
      (∀ ⦃X : Aff p⦄ ⦃S : Sieve X⦄, S ∈ proTopology p X → S.functorPushforward (affine p) ∈ K _) :=
  generators le_rfl K

theorem v_generators (K : GrothendieckTopology (Space p)) :
    topology (vTopology p) ≤ K ↔
      (∀ ⦃T : Space p⦄ ⦃S : Sieve T⦄, OpenCover S → S ∈ K T) ∧
      (∀ ⦃X : Aff p⦄ ⦃S : Sieve X⦄, S ∈ vTopology p X → S.functorPushforward (affine p) ∈ K _) :=
  generators (pro_le_v _) K

end ScottishSixteen.Support.Perf.Space
end
