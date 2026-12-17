module

public import LocalPerfectoid.Questions.Q25.Varying

/-! # Independence of the compatible integral subrings and parameter

The transition maps need only be continuous. The chosen integral subrings
define a lattice whose image under every compatible continuous family into
a uniform target has one common bound.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter UniformSpace
open scoped Pointwise

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S T : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    (hq : ∀ i j h, ∀ a ∈ (T i).plus, σ i j h a ∈ (T j).plus)
    {π τ : A 0} (hπ : IsPseudoUniformizer π) (hτ : IsPseudoUniformizer τ)

/-- Into a uniform target, continuity can be tested on the levels. -/
theorem continuous_of_levels {B : Type*} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] [IsUniform B]
    (g : Col S σ hc hp hπ →+* B)
    (hg : ∀ i, Continuous (g.comp (level S σ hc hp hπ i))) : Continuous g := by
  have hn : IsTopologicallyNilpotent (g (unit S σ hc hp hπ)) :=
    hπ.isTopologicallyNilpotent.map (hg 0)
  have hb (x : lattice S σ hc hp hπ) : g x ∈ powerBoundedSubring B := by
    obtain ⟨i, a, ha, he⟩ := (lattice_iff S σ hc hp hπ _).mp x.property
    rw [← he]
    exact mem_powerBoundedSubring.mpr
      (((S i).isRingOfIntegralElements.isPowerBounded_of_mem ha).map_of_isTateRing
        (hg i).continuousAt)
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨n, hn'⟩ := IsUniform.isBounded_powerBoundedSubring.exists_pow_mul_subset hn hU
  rw [Filter.mem_map]
  refine (basis S σ hc hp hπ).mem_iff.mpr ⟨n, trivial, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := mem_awayNhd.mp hy
  change (unit S σ hc hp hπ : Col S σ hc hp hπ) ^ n * x.val = y at hx
  change g y ∈ U
  rw [← hx, map_mul, map_pow]
  exact hn' (Set.mul_mem_mul (Set.mem_singleton _) (hb x))

/-- A compatible continuous family into a complete Hausdorff uniform Huber
ring has a unique continuous extension. It need not preserve any plus rings. -/
theorem limit_lift {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsHuberRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
    (f : ∀ i, A i →+* B) (hf : ∀ i, Continuous (f i))
    (he : ∀ i j h, (f j).comp (σ i j h) = f i) :
    ∃! F : Limit S σ hc hp hπ →+* B,
      Continuous F ∧ ∀ i, F.comp (inclusion S σ hc hp hπ i) = f i := by
  let g : Col S σ hc hp hπ →+* B :=
    DirectLimit.Ring.lift A σ B f fun i j h a ↦ DFunLike.congr_fun (he i j h) a
  have hg : Continuous g := continuous_of_levels S σ hc hp hπ g hf
  let F := Completion.extensionHom g hg
  have hF : Continuous F := Completion.continuous_extension
  have hfi (i : ℕ) : F.comp (inclusion S σ hc hp hπ i) = f i :=
    RingHom.ext fun a ↦ Completion.extensionHom_coe g hg (level S σ hc hp hπ i a)
  refine ⟨F, ⟨hF, hfi⟩, ?_⟩
  rintro G ⟨hG, hgi⟩
  apply RingHom.ext
  intro x
  refine Completion.induction_on x (isClosed_eq hG hF) ?_
  intro y
  obtain ⟨i, a, rfl⟩ := repr S σ hc hp hπ y
  exact DFunLike.congr_fun ((hgi i).trans (hfi i).symm) a

/-- The identity on the algebraic direct limit compares the two topologies. -/
def colChange : Col S σ hc hp hπ ≃+* Col T σ hc hq hτ :=
  RingEquiv.refl (DirectLimit A σ)

theorem colChange_continuous : Continuous (colChange S T σ hc hp hq hπ hτ) :=
  continuous_of_levels S σ hc hp hπ (colChange S T σ hc hp hq hπ hτ).toRingHom
    (level_cont T σ hc hq hτ)

/-- Canonical ring isomorphism after separated completion. This is independent
of both the compatible integral subrings and the pseudouniformizer. -/
def limitChange : Limit S σ hc hp hπ ≃+* Limit T σ hc hq hτ :=
  Completion.mapRingEquiv (colChange S T σ hc hp hq hπ hτ)
    (colChange_continuous S T σ hc hp hq hπ hτ)
    (colChange_continuous T S σ hc hq hp hτ hπ)

theorem limitChange_continuous : Continuous (limitChange S T σ hc hp hq hπ hτ) :=
  Completion.continuous_mapRingEquiv _ _ _

theorem limitChange_symm_continuous : Continuous (limitChange S T σ hc hp hq hπ hτ).symm :=
  Completion.continuous_mapRingEquiv_symm _ _ _

@[simp] theorem limitChange_inclusion (i : ℕ) (a : A i) :
    limitChange S T σ hc hp hq hπ hτ (inclusion S σ hc hp hπ i a) =
      inclusion T σ hc hq hτ i a := by
  let f := colChange S T σ hc hp hq hπ hτ
  have h : UniformContinuous f :=
    uniformContinuous_of_continuousAt_zero f
    (colChange_continuous S T σ hc hp hq hπ hτ).continuousAt
  exact (Completion.mapRingEquiv_apply f (colChange_continuous S T σ hc hp hq hπ hτ)
    (colChange_continuous T S σ hc hq hp hτ hπ) _).trans
    (Completion.map_coe h (level S σ hc hp hπ i a))

theorem change_plus_parameter (p : ℕ) :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔
      IsPerfectoidTateRing p (Limit T σ hc hq hτ) := by
  let e := limitChange S T σ hc hp hq hπ hτ
  have he := limitChange_continuous S T σ hc hp hq hπ hτ
  have he' := limitChange_symm_continuous S T σ hc hp hq hπ hτ
  constructor
  · intro _
    exact IsPerfectoidTateRing.of_ringEquiv e he he'
  · intro _
    exact IsPerfectoidTateRing.of_ringEquiv e.symm he' he

theorem change_plus (p : ℕ) :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔
      IsPerfectoidTateRing p (Limit T σ hc hq hπ) :=
  change_plus_parameter S T σ hc hp hq hπ hπ p

end ScottishTwentyFive.Eventual.Varying
end
