module
public import LocalPerfectoid.Questions.Q25.ReturnMaps

/-! # The affinoid criterion on actual return cones -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishTwentyOne.Tilde Model Local ScottishBook.Question26

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
    [CompleteSpace A] (P : PairOfDefinition A)
    (hs : IsSheafyForEveryPresentation (powerBoundedSubring A))
    (f : A →+* A) (hc : Continuous f) {Y : PreAdicSpace.{0}}
    (T : PathCone (dynamics P hs f hc) Y)

/-- On a uniform affinoid cover the finite-stage sections approximate each
scalar locally. The pullbacks here are those of the actual level morphisms. -/
def Approximable : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsUniform B) (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : presentationLimitPreAdicSpace Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ Y),
    IsOpenImmersion w ∧ y ∈ Set.range w.base ∧
    let v := onChart P hs f hc T S Q hQ w
    LocallyApproximable S hS Q hQ (fun _ ↦ P) (fun i ↦ (v i).toRingHom)
      (fun i ↦ (v i).continuous_toRingHom) (fun i ↦ (v i).map_mem_plus)

abbrev points := (point_paths P hs f hc T).choose

theorem Approximable.atlas (h : Approximable P hs f hc T) :
    UniformAtlas f Y (points P hs f hc T) (scalars P hs f hc T) := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
  let v := onChart P hs f hc T S Q hQ w
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, hS, Q, hQ, w, fun _ ↦ P,
    fun i ↦ (v i).toRingHom, fun i ↦ (v i).continuous_toRingHom,
    fun i ↦ (v i).map_mem_plus, hw, hy, chart_compat P hs f hc T S hS Q hQ w, ?_,
    chart_sections P hs f hc T S hS Q hQ w, hd⟩
  intro z i
  exact (congrArg Subtype.val ((point_paths P hs f hc T).choose_spec _ _)).trans
    (chart_point P hs f hc T S hS Q hQ w i z)

variable (p : ℕ) [Fact p.Prime]

/-- The usual tilde-limit density requirement on a perfectoid affinoid cover.
The finite-level opens may be arbitrary. -/
def DensePerfectCharts : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsPerfectoidTateRing p B) (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : presentationLimitPreAdicSpace Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ Y),
    IsOpenImmersion w ∧ y ∈ Set.range w.base ∧
    let v := onChart P hs f hc T S Q hQ w
    DenseLocal S hS Q hQ (fun _ ↦ P) (fun i ↦ (v i).toRingHom)
      (fun i ↦ (v i).continuous_toRingHom) (fun i ↦ (v i).map_mem_plus)

omit [Fact p.Prime] in
theorem DensePerfectCharts.atlas (h : DensePerfectCharts P hs f hc T p) :
    PerfectAtlas f Y (points P hs f hc T) (scalars P hs f hc T) p := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
  let v := onChart P hs f hc T S Q hQ w
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, hS, Q, hQ, w, fun _ ↦ P,
    fun i ↦ (v i).toRingHom, fun i ↦ (v i).continuous_toRingHom,
    fun i ↦ (v i).map_mem_plus, hw, hy, chart_compat P hs f hc T S hS Q hQ w, ?_,
    chart_sections P hs f hc T S hS Q hQ w, hd⟩
  intro z i
  exact (congrArg Subtype.val ((point_paths P hs f hc T).choose_spec _ _)).trans
    (chart_point P hs f hc T S hS Q hQ w i z)

omit [Fact p.Prime] in
theorem DensePerfectCharts.approx (h : DensePerfectCharts P hs f hc T p) :
    Approximable P hs f hc T := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
  have := IsPerfectoidTateRing.isUniform p (R := B)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, hS, Q, hQ, w, hw, hy, ?_⟩
  intro _ z b
  refine ⟨⊤, Opens.mem_top z, ?_⟩
  apply closure_minimal _ (isClosed_closure.preimage (coeff_cont S Q ⊤)) (hd b)
  exact fun _ h' ↦ subset_closure h'

omit [Fact p.Prime] in
theorem densePerfectCharts_of_affinoid (h : IsPerfectoidAffinoid p Y)
    (hd : Dense (⋃ i, Set.range (scalars P hs f hc T i))) :
    DensePerfectCharts P hs f hc T p := by
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, ⟨φ⟩⟩ := h
  let v := onChart P hs f hc T S Q hQ φ.inv
  let I := presentationLimitPreAdicSpaceTopIso Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
  have hI (b : B) : I.hom.val (I.inv.val b) = b :=
    congrArg (fun g ↦ g.val b) I.inv_hom_id
  intro y
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, hS, Q, hQ, φ.inv, inferInstance,
    ⟨φ.hom.base y, congrArg (fun g ↦ g.base y) φ.hom_inv_id⟩, ?_⟩
  intro _ b
  have hg : I.hom.val (φ.inv.appTop (φ.hom.appTop (I.inv.val b))) = b := by
    rw [← RingHom.comp_apply φ.inv.appTop, ← PreAdicSpace.Hom.appTop_comp, φ.inv_hom_id,
      PreAdicSpace.Hom.appTop_id, RingHom.id_apply, hI]
  rw [← hg]
  apply closure_minimal _ (isClosed_closure.preimage
    (I.hom.property.comp φ.inv.continuous_appTop)) (hd _)
  intro z hz
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hz
  apply subset_closure
  have h' : ⊤ ≤ (Opens.map (spaComapTopHom (v i).toRingHom (v i).continuous_toRingHom
      (v i).map_mem_plus)).obj ⊤ := fun _ _ ↦ trivial
  refine ⟨i, ⊤, h', scalar P ⊤ a, ?_⟩
  rw [pull_scalar, Function.comp_apply, chart_sections P hs f hc T S hS Q hQ φ.inv]
  exact congrArg (coeff S Q ⊤) (hI _).symm

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K A] [Nontrivial A] [IsPerfectoidField p K]
    (hA : IsAffinoidAlgebra K A) (σ : A →ₐ[K] A) (hf : σ.Finite)
    (hσ : Continuous σ.toRingHom) (U : PathCone (dynamics P hs σ.toRingHom hσ) Y)

include hf in
theorem finite_return (hY : isSheafy Y) (h : Approximable P hs σ.toRingHom hσ U)
    (H : Condition hA σ p) :
    IsPerfectoidAffinoid p Y ∧ Dense (⋃ i, Set.range (scalars P hs σ.toRingHom hσ U i)) :=
  uniform_affinoid _ _ _ _ _ hY (Approximable.atlas _ _ _ _ _ h)
    ((Stable.affinoid_iff p hA σ hf).mpr H)

include hf in
theorem finite_return_dense (hY : isSheafy Y) (h : DensePerfectCharts P hs σ.toRingHom hσ U p) :
    Condition hA σ p ∧ IsPerfectoidAffinoid p Y ∧
      Dense (⋃ i, Set.range (scalars P hs σ.toRingHom hσ U i)) :=
  perfect_atlas_affinoid _ _ _ hA σ hf hY _ (DensePerfectCharts.atlas _ _ _ _ _ _ h)

include hf in
theorem finite_return_iff (hY : isSheafy Y) :
    DensePerfectCharts P hs σ.toRingHom hσ U p ↔
      Approximable P hs σ.toRingHom hσ U ∧ Condition hA σ p := by
  refine ⟨fun h ↦ ⟨DensePerfectCharts.approx _ _ _ _ _ _ h,
    (finite_return_dense _ _ p hA σ hf _ U hY h).1⟩, fun h ↦ ?_⟩
  have H := finite_return _ _ p hA σ hf _ U hY h.1 h.2
  exact densePerfectCharts_of_affinoid _ _ _ _ _ _ H.1 H.2

end ScottishTwentyFive.Eventual.Rigid
end
