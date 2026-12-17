module

public import LocalPerfectoid.Questions.Q18.Plus

/-! # The completed analytic tower on complete uniform affinoid tests -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Analytic
open TauCeti TauCeti.Huber UniformSpace Topology Filter
open scoped Pointwise

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)
    {B : Type*} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [IsUniform B]

/-- A map from the algebraic union to a uniform Huber ring is continuous
as soon as each restriction is continuous. The common bound is the whole
power-bounded subring of the target. -/
theorem continuous_of_levels (g : Col σ hi hπ →+* B)
    (hg : ∀ i, Continuous (g.comp (level σ hi hπ i))) : Continuous g := by
  have hn : IsTopologicallyNilpotent (g (unit σ hi hπ)) :=
    hπ.isTopologicallyNilpotent.map (hg 0)
  have hb (x : lattice σ hi hπ) : g x ∈ powerBoundedSubring B := by
    obtain ⟨i,a,ha,he⟩ := (lattice_iff σ hi hπ _).mp x.property
    rw [←he]
    exact mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp ha).map_of_isTateRing (hg i).continuousAt)
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  intro U hU
  obtain ⟨n,hn'⟩ := IsUniform.isBounded_powerBoundedSubring.exists_pow_mul_subset hn hU
  rw [Filter.mem_map]
  refine (basis σ hi hπ).mem_iff.mpr ⟨n,trivial,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := mem_awayNhd.mp hy
  change (unit σ hi hπ : Col σ hi hπ)^n * x.val = y at hx
  change g y ∈ U
  rw [←hx,map_mul,map_pow]
  exact hn' (Set.mul_mem_mul (Set.mem_singleton _) (hb x))

variable [∀ i, IsUniform (A i)]
    (S : ∀ i, Pair (A i))
    (hs : ∀ i j (h : i ≤ j), ∀ x ∈ (S i).plus, σ i j h x ∈ (S j).plus)
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] (D : Pair B)

set_option maxHeartbeats 1200000 in
/-- Compatible morphisms from every stage to a complete Hausdorff uniform
Huber pair extend uniquely to the completed tower, for any compatible
choice of the finite-level plus rings. -/
theorem limitPair_lift (f : ∀ i, (S i).Hom D)
    (hf : ∀ i j (h : i ≤ j), (f j).toRingHom.comp (σ i j h) = (f i).toRingHom) :
    ∃! F : (limitPair σ hi hπ S hs).Hom D,
      ∀ i, F.comp (stageHom σ hi hπ S hs i) = f i := by
  let g : Col σ hi hπ →+* B := DirectLimit.Ring.lift A σ B
    (fun i ↦ (f i).toRingHom) (fun i j h a ↦ DFunLike.congr_fun (hf i j h) a)
  let G : (colPair σ hi hπ S hs).Hom D :=
    { toRingHom := g
      continuous_toRingHom := continuous_of_levels σ hi hπ g fun i ↦
        (f i).continuous_toRingHom
      map_mem_plus := by
        intro x hx
        obtain ⟨i,a,ha,rfl⟩ := plus_repr σ hi hπ S hs x hx
        exact (f i).map_mem_plus a ha }
  refine ⟨G.extension,?_,?_⟩
  · intro i
    apply Pair.Hom.ext
    erw [Pair.Hom.toRingHom_comp]
    exact RingHom.ext fun a ↦ G.extension_toRingHom_coe (level σ hi hπ i a)
  · intro F hF
    apply Pair.Hom.ext_completion (S := colPair σ hi hπ S hs)
    rw [Pair.Hom.extension_comp_completionHom]
    apply Pair.Hom.ext
    apply RingHom.ext
    intro x
    obtain ⟨i,a,rfl⟩ := repr σ hi hπ x
    have hl := congrArg Pair.Hom.toRingHom (hF i)
    erw [Pair.Hom.toRingHom_comp] at hl
    erw [Pair.Hom.toRingHom_comp,Pair.Hom.toRingHom_completionHom]
    exact DFunLike.congr_fun hl a

end ScottishEighteen.Analytic
end
