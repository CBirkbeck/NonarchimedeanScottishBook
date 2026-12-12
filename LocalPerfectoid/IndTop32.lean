module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
public import TauCeti.Topology.Algebra.Module.Finite
public import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Problem 32. Separatedness of finite modules after extension of scalars

Let S be noetherian and let D be a complete Hausdorff Tate S-algebra, flat
over S, in which all extended ideals are closed. The module topology on
D ⊗[S] M for finite M is Hausdorff. Injections of finite S-modules give
closed embeddings in these topologies.

We induct on a finite generating set. Adjoining one generator to N gives
a presentation S × N → M whose kernel embeds in the first coordinate.
After flat base change that projection is a closed embedding by the
open mapping theorem applied to an extended ideal. Thus the kernel itself
is closed in D ⊗[S] (S × N) by the closed graph argument.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.IndTop32
open TauCeti TauCeti.Huber Topology TensorProduct

noncomputable section
set_option maxHeartbeats 1200000

section Linear

variable (D : Type*) [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [CompleteSpace D] [IsTopologicalRing D] [IsTateRing D]
  {E F : Type*} [AddCommGroup E] [Module D E] [TopologicalSpace E] [IsModuleTopology D E]
  [AddCommGroup F] [Module D F] [TopologicalSpace F] [IsModuleTopology D F]

theorem completelyMetrizable [Module.Finite D F] [T2Space F] :
    TopologicalSpace.IsCompletelyMetrizableSpace F := by
  have ht : @T2Space F (moduleTopology D F) := by
    rw [← eq_moduleTopology D F]
    infer_instance
  rw [eq_moduleTopology D F]
  let : TopologicalSpace F := moduleTopology D F
  let := IsModuleTopology.isTopologicalAddGroup D F
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace F := completeSpace_moduleTopology (A := D)
  have : FirstCountableTopology F := firstCountableTopology_moduleTopology (A := D)
  have : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

theorem closedEmbedding_of_closed [Module.Finite D E] [Module.Finite D F] [T2Space F]
    (f : E →ₗ[D] F) (hf : Function.Injective f) (hc : IsClosed (f.range : Set F)) :
    IsClosedEmbedding f := by
  have := IsModuleTopology.isTopologicalAddGroup D F
  have := completelyMetrizable (F := F) D
  have : TopologicalSpace.IsCompletelyMetrizableSpace f.range := hc.isCompletelyMetrizableSpace
  have : Module.Finite D f.range := Module.Finite.range f
  have : IsModuleTopology D f.range := IsTateRing.isModuleTopology
  let e := (LinearEquiv.ofInjective f hf).toContinuousLinearEquivOfIsModuleTopology
  have h := hc.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding
  change IsClosedEmbedding (Subtype.val ∘ e) at h
  unfold e at h
  rw [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology] at h
  exact h

end Linear

section Algebra

variable {S : Type*} [CommRing S] (D : Type*) [CommRing D] [Algebra S D]
  {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

theorem baseIdeal_range (f : M →ₗ[S] S) :
    LinearMap.range ((AlgebraTensorModule.rid S D D).toLinearMap.comp (f.baseChange D)) =
      Ideal.map (algebraMap S D) f.range := by
  rw [LinearMap.range_comp, LinearMap.range_baseChange, Submodule.baseChange_eq_span,
    Submodule.map_span, Submodule.map_coe, Set.image_image]
  change Submodule.span D _ = Submodule.span D ((algebraMap S D) '' (f.range : Set S))
  congr 1
  apply Set.image_congr
  intro s _
  change s • (1 : D) = algebraMap S D s
  rw [Algebra.smul_def, mul_one]

theorem injective_baseChange [Module.Flat S D] (i : M →ₗ[S] N)
    (hi : Function.Injective i) : Function.Injective (i.baseChange D) :=
  Module.Flat.lTensor_preserves_injective_linearMap i hi

theorem injective_coordinates :
    Function.Injective
      (((LinearMap.fst S S N).baseChange D).prod ((LinearMap.snd S S N).baseChange D)) := by
  let l := (LinearMap.inl S S N).baseChange D
  let r := (LinearMap.inr S S N).baseChange D
  have h : (l.coprod r).comp
      (((LinearMap.fst S S N).baseChange D).prod ((LinearMap.snd S S N).baseChange D)) =
      LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro d x
    change d ⊗ₜ[S] (x.1, (0 : N)) + d ⊗ₜ[S] ((0 : S), x.2) = d ⊗ₜ[S] x
    rw [← tmul_add]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)
  exact Function.LeftInverse.injective (g := l.coprod r) (fun z => DFunLike.congr_fun h z)

end Algebra

section Induction

variable {S : Type*} [CommRing S] [IsNoetherianRing S]
  (D : Type*) [CommRing D] [Algebra S D] [Module.Flat S D] [UniformSpace D]
  [IsUniformAddGroup D] [CompleteSpace D] [T2Space D] [IsTopologicalRing D] [IsTateRing D]
  {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

omit [IsNoetherianRing S] [Module.Flat S D] [IsUniformAddGroup D] [CompleteSpace D]
  [IsTateRing D] in
theorem t2_prod (hN : @T2Space (D ⊗[S] N) (moduleTopology D (D ⊗[S] N))) :
    @T2Space (D ⊗[S] (S × N)) (moduleTopology D (D ⊗[S] (S × N))) := by
  let : TopologicalSpace (D ⊗[S] (S × N)) := moduleTopology D _
  let : TopologicalSpace (D ⊗[S] N) := moduleTopology D _
  let : TopologicalSpace (D ⊗[S] S) := moduleTopology D _
  have : T2Space (D ⊗[S] S) := T2Space.of_injective_continuous
    (AlgebraTensorModule.rid S D D).injective
    (IsModuleTopology.continuous_of_linearMap (AlgebraTensorModule.rid S D D).toLinearMap)
  have := IsModuleTopology.isTopologicalAddGroup D (D ⊗[S] S)
  have := IsModuleTopology.isTopologicalAddGroup D (D ⊗[S] N)
  exact T2Space.of_injective_continuous (injective_coordinates D)
    (IsModuleTopology.continuous_of_linearMap _)

omit [IsNoetherianRing S] in
theorem closed_of_coordinate [Module.Finite S M]
    [TopologicalSpace (D ⊗[S] N)] [IsModuleTopology D (D ⊗[S] N)] [T2Space (D ⊗[S] N)]
    (i : M →ₗ[S] N) (p : N →ₗ[S] S) (hi : Function.Injective (p.comp i))
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    IsClosed ((i.baseChange D).range : Set (D ⊗[S] N)) := by
  let : TopologicalSpace (D ⊗[S] M) := moduleTopology D _
  have := IsModuleTopology.isTopologicalAddGroup D (D ⊗[S] N)
  let e := AlgebraTensorModule.rid S D D
  have h := closedEmbedding_of_closed D (e.toLinearMap.comp ((p.comp i).baseChange D))
    (e.injective.comp (injective_baseChange D _ hi)) (by
      unfold e
      rw [baseIdeal_range]
      exact hc _)
  rw [LinearMap.baseChange_comp, ← LinearMap.comp_assoc] at h
  exact (isProperMap_of_comp_of_t2
    (IsModuleTopology.continuous_of_linearMap (i.baseChange D))
    (IsModuleTopology.continuous_of_linearMap (e.toLinearMap.comp (p.baseChange D)))
    h.isProperMap).isClosedMap.isClosed_range

theorem t2_adjoin (hN : @T2Space (D ⊗[S] N) (moduleTopology D (D ⊗[S] N)))
    [Module.Finite S N] (f : S × N →ₗ[S] M) (hf : Function.Surjective f)
    (hi : Function.Injective ((LinearMap.fst S S N).comp f.ker.subtype))
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    @T2Space (D ⊗[S] M) (moduleTopology D (D ⊗[S] M)) := by
  let : TopologicalSpace (D ⊗[S] (S × N)) := moduleTopology D _
  have : T2Space (D ⊗[S] (S × N)) := t2_prod D hN
  apply (t2Space_moduleTopology_iff_isClosed_ker (LinearMap.baseChange_surjective D hf)).mpr
  rw [LinearMap.ker_baseChange]
  exact closed_of_coordinate D f.ker.subtype _ hi hc

theorem t2_span {s : Set M} (hs : s.Finite)
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    @T2Space (D ⊗[S] ↥(Submodule.span S s)) (moduleTopology D _) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [Submodule.span_empty]
    infer_instance
  | @insert x s _ hs ih =>
    let N := Submodule.span S s
    let P := Submodule.span S (insert x s)
    have : Module.Finite S N := Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
    have hle : N ≤ P := Submodule.span_mono (Set.subset_insert _ _)
    let f : S × N →ₗ[S] P :=
      (LinearMap.toSpanSingleton S P ⟨x, Submodule.subset_span (Set.mem_insert x s)⟩).coprod
        (Submodule.inclusion hle)
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨a,z,hz,he⟩ := Submodule.mem_span_insert.mp y.property
      exact ⟨(a,⟨z,hz⟩), Subtype.ext he.symm⟩
    refine t2_adjoin D ih f hf ?_ hc
    intro u v he
    change u.val.1 = v.val.1 at he
    have hk (w : f.ker) : w.val.1 • x + (w.val.2 : M) = 0 :=
      congrArg (fun t : P => t.val) (LinearMap.mem_ker.mp w.property)
    refine Subtype.ext (Prod.ext he (Subtype.ext ?_))
    apply add_left_cancel (a := v.val.1 • x)
    rw [hk v, ← he, hk u]

end Induction

/-- Hausdorffness for every finite S-module with the quotient topology. -/
theorem t2_baseChange (S D M : Type*) [CommRing S] [IsNoetherianRing S]
    [CommRing D] [Algebra S D] [Module.Flat S D] [UniformSpace D]
    [IsUniformAddGroup D] [CompleteSpace D] [T2Space D] [IsTopologicalRing D] [IsTateRing D]
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    [TopologicalSpace (D ⊗[S] M)] [IsModuleTopology D (D ⊗[S] M)]
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    T2Space (D ⊗[S] M) := by
  obtain ⟨s, hs, htop⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := S) (M := M))
  have ht := t2_span D hs hc
  rw [htop] at ht
  let : TopologicalSpace (D ⊗[S] ↥(⊤ : Submodule S M)) := moduleTopology D _
  let e := (Submodule.topEquiv (R := S) (M := M)).baseChange S D _ _
  exact T2Space.of_injective_continuous e.symm.injective
    (by
      have := IsModuleTopology.isTopologicalAddGroup D (D ⊗[S] ↥(⊤ : Submodule S M))
      exact IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)

section Embedding

variable {S : Type*} [CommRing S] [IsNoetherianRing S]
  (D : Type*) [CommRing D] [Algebra S D] [Module.Flat S D] [UniformSpace D]
  [IsUniformAddGroup D] [CompleteSpace D] [T2Space D] [IsTopologicalRing D] [IsTateRing D]
  {M N : Type*} [AddCommGroup M] [Module S M] [Module.Finite S M]
  [AddCommGroup N] [Module S N] [Module.Finite S N]
  [TopologicalSpace (D ⊗[S] M)] [IsModuleTopology D (D ⊗[S] M)]
  [TopologicalSpace (D ⊗[S] N)] [IsModuleTopology D (D ⊗[S] N)]

omit [Module.Finite S M] [TopologicalSpace (D ⊗[S] M)] [IsModuleTopology D (D ⊗[S] M)] in
theorem isClosed_range_baseChange (i : M →ₗ[S] N)
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    IsClosed ((i.baseChange D).range : Set (D ⊗[S] N)) := by
  let : TopologicalSpace (D ⊗[S] (N ⧸ i.range)) := moduleTopology D _
  have := t2_baseChange S D (N ⧸ i.range) hc
  have := IsModuleTopology.isTopologicalAddGroup D (D ⊗[S] (N ⧸ i.range))
  have h := IsModuleTopology.continuous_of_linearMap (i.range.mkQ.baseChange D)
  rw [LinearMap.range_baseChange, ← Submodule.ker_mkQ i.range, ← LinearMap.ker_baseChange]
  exact isClosed_singleton.preimage h

/-- Each injection of finite modules remains a closed topological embedding. -/
theorem closedEmbedding_baseChange (i : M →ₗ[S] N) (hi : Function.Injective i)
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    IsClosedEmbedding (i.baseChange D) := by
  have := t2_baseChange S D N hc
  exact closedEmbedding_of_closed D _ (injective_baseChange D i hi)
    (isClosed_range_baseChange D i hc)

end Embedding

/-- The canonical uniformity gives completeness and Hausdorffness, independently
of the choice of generators in a finite presentation. -/
theorem naturallyComplete_baseChange (S D M : Type*) [CommRing S] [IsNoetherianRing S]
    [CommRing D] [Algebra S D] [Module.Flat S D] [UniformSpace D]
    [IsUniformAddGroup D] [CompleteSpace D] [T2Space D] [IsTopologicalRing D] [IsTateRing D]
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    IsNaturallyComplete D (D ⊗[S] M) := by
  let : TopologicalSpace (D ⊗[S] M) := moduleTopology D _
  exact isNaturallyComplete_iff_t2Space.mpr (t2_baseChange S D M hc)

/-- Completeness in any compatible additive uniformity. -/
theorem complete_baseChange (S D M : Type*) [CommRing S] [IsNoetherianRing S]
    [CommRing D] [Algebra S D] [Module.Flat S D] [UniformSpace D]
    [IsUniformAddGroup D] [CompleteSpace D] [T2Space D] [IsTopologicalRing D] [IsTateRing D]
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    [UniformSpace (D ⊗[S] M)] [IsUniformAddGroup (D ⊗[S] M)] [IsModuleTopology D (D ⊗[S] M)]
    (hc : ∀ I : Ideal S, IsClosed (Ideal.map (algebraMap S D) I : Set D)) :
    CompleteSpace (D ⊗[S] M) :=
  (isNaturallyComplete_iff.mp (naturallyComplete_baseChange S D M hc)).1

section Continuity

variable {S D M : Type*} [CommRing S] [CommRing D] [Algebra S D] [TopologicalSpace D]
  [AddCommGroup M] [Module S M] [TopologicalSpace (D ⊗[S] M)] [IsModuleTopology D (D ⊗[S] M)]

/-- Maps to topological modules are continuous without finiteness of the target. -/
theorem continuous_from_baseChange {E : Type*} [AddCommGroup E] [Module D E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul D E]
    (f : D ⊗[S] M →ₗ[D] E) : Continuous f :=
  IsModuleTopology.continuous_of_linearMap f

/-- Every finite generating tuple gives the same quotient topology. -/
theorem isOpenQuotientMap_presentation [IsTopologicalRing D] {n : ℕ}
    (q : (Fin n → D) →ₗ[D] D ⊗[S] M) (hq : Function.Surjective q) :
    IsOpenQuotientMap q :=
  IsModuleTopology.isOpenQuotientMap_of_surjective hq

end Continuity

end
end LocalPerfectoid.ScottishBook.IndTop32
