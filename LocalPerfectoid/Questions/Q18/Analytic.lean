module
public import LocalPerfectoid.Questions.Q18.Completion
public import LocalPerfectoid.Questions.Q21.TwentyOneEmbedding
public import LocalPerfectoid.Questions.Q21.Tilde
public import TauCeti.RingTheory.Huber.DirectLimit

/-! # Analytic topology and separated completion of a tower of Tate rings

For an arbitrary tower of uniform Tate rings with topological embeddings
take the direct limit of the power-bounded subrings and a pseudouniformizer
from the bottom level. The resulting adic topology on the ring colimit
induces the given topology at every finite level. No norms are chosen.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Analytic
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter UniformSpace
open ScottishTwentyOne.Tilde
open scoped Pointwise
variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)

/-- The ring colimit equipped below with its analytic topology. -/
def Col (_hi : ∀ i j h, IsEmbedding (σ i j h)) (_hπ : IsPseudoUniformizer π) :=
  DirectLimit A σ

instance : CommRing (Col σ hi hπ) := inferInstanceAs (CommRing (DirectLimit A σ))

def level (i : ℕ) : A i →+* Col σ hi hπ := DirectLimit.Ring.of A σ i

omit [∀ i, IsTateRing (A i)] [∀ i, IsTopologicalRing (A i)] in
theorem repr (x : Col σ hi hπ) : ∃ i a, level σ hi hπ i a = x := by
  obtain ⟨i, a, h⟩ := DirectLimit.exists_eq_mk σ x
  exact ⟨i, a, h.symm⟩

omit [∀ i, IsTateRing (A i)] [∀ i, IsTopologicalRing (A i)] in
theorem compat (i j : ℕ) (h : i ≤ j) (a : A i) :
    level σ hi hπ j (σ i j h a) = level σ hi hπ i a :=
  DirectLimit.Ring.of_f (G := A) (f := σ) h a

omit [∀ i, IsTateRing (A i)] [∀ i, IsTopologicalRing (A i)] in
theorem injective (i : ℕ) : Function.Injective (level σ hi hπ i) :=
  DirectLimit.mk_injective σ (fun i j h ↦ (hi i j h).injective) i

def lattice : Subring (Col σ hi hπ) :=
  ⨆ i, (powerBoundedSubring (A i)).map (level σ hi hπ i)

theorem level_mem (i : ℕ) (a : A i) (ha : a ∈ powerBoundedSubring (A i)) :
    level σ hi hπ i a ∈ lattice σ hi hπ :=
  le_iSup (fun j ↦ (powerBoundedSubring (A j)).map (level σ hi hπ j)) i
    (Subring.mem_map.mpr ⟨a, ha, rfl⟩)

theorem lattice_iff (x : Col σ hi hπ) : x ∈ lattice σ hi hπ ↔
    ∃ i, ∃ a ∈ powerBoundedSubring (A i), level σ hi hπ i a = x := by
  have h : Monotone fun i ↦ (powerBoundedSubring (A i)).map (level σ hi hπ i) := by
    rintro i j hij _ ⟨a, ha, rfl⟩
    exact ⟨σ i j hij a, plus (hi i j hij).continuous a ha, compat σ hi hπ i j hij a⟩
  rw [lattice, Subring.mem_iSup_of_directed h.directed_le]
  rfl

theorem level_mem_iff (i : ℕ) (a : A i) :
    level σ hi hπ i a ∈ lattice σ hi hπ ↔ a ∈ powerBoundedSubring (A i) := by
  refine ⟨fun h ↦ ?_, level_mem σ hi hπ i a⟩
  obtain ⟨j, b, hb, he⟩ := (lattice_iff σ hi hπ _).mp h
  let k := max i j
  have hik : i ≤ k := le_max_left _ _
  have hjk : j ≤ k := le_max_right _ _
  have eq : σ i k hik a = σ j k hjk b := injective σ hi hπ k (by rw [compat, compat, he])
  apply mem_powerBoundedSubring.mpr
  apply ScottishTwentyOne.Gauss.reflects_power_bounded _ (hi i k hik)
  rw [eq]
  exact mem_powerBoundedSubring.mp (plus (hi j k hjk).continuous b hb)

def unit : lattice σ hi hπ :=
  ⟨level σ hi hπ 0 π, level_mem σ hi hπ 0 _ (mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent))⟩

instance : IsLocalization.Away (unit σ hi hπ) (Col σ hi hπ) :=
  TauCeti.Huber.DirectLimit.isLocalization_away (compat σ hi hπ)
    (fun i j h ↦ (hi i j h).continuous) (fun i ↦ powerBoundedSubring (A i))
    (fun _ ↦ isOpen_powerBoundedSubring _) (level_mem σ hi hπ) hπ rfl (repr σ hi hπ)

instance : UniformSpace (Col σ hi hπ) := awayUniformSpace (unit σ hi hπ) _
instance : IsUniformAddGroup (Col σ hi hπ) :=
  isUniformAddGroup_awayUniformSpace (π := unit σ hi hπ)
instance : IsTopologicalRing (Col σ hi hπ) :=
  isTopologicalRing_awayTopology (π := unit σ hi hπ)

theorem basis : (𝓝 (0 : Col σ hi hπ)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ (awayNhd (unit σ hi hπ) (Col σ hi hπ) n : Set _)) :=
  hasBasis_nhds_zero_awayTopology

instance : IsTateRing (Col σ hi hπ) := isTateRing_of_hasBasis (basis σ hi hπ)

theorem preimage (i n : ℕ) :
    level σ hi hπ i ⁻¹' (awayNhd (unit σ hi hπ) (Col σ hi hπ) n : Set _) =
      σ 0 i (Nat.zero_le _) π ^ n • (powerBoundedSubring (A i) : Set (A i)) := by
  let u := σ 0 i (Nat.zero_le _) π
  have hu : IsUnit (u ^ n) := (hπ.isUnit.map _).pow _
  have he : level σ hi hπ i (u ^ n) = (unit σ hi hπ : Col σ hi hπ) ^ n := by
    rw [map_pow]
    exact congrArg (· ^ n) (compat σ hi hπ 0 i (Nat.zero_le _) π)
  ext a
  rw [Set.mem_preimage, SetLike.mem_coe, mem_awayNhd, Set.mem_smul_set]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx⟩ := (show u ^ n ∣ a from hu.dvd)
    refine ⟨x, (level_mem_iff σ hi hπ i x).mp ?_, hx.symm⟩
    have eq : (b : Col σ hi hπ) = level σ hi hπ i x := by
      apply (hu.map (level σ hi hπ i)).mul_left_cancel
      rw [← map_mul, ← hx, he]
      exact hb
    exact eq ▸ b.property
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨_, level_mem σ hi hπ i x hx⟩, ?_⟩
    change (unit σ hi hπ : Col σ hi hπ) ^ n * level σ hi hπ i x =
      level σ hi hπ i (u ^ n * x)
    rw [map_mul, he]

variable [∀ i, IsUniform (A i)]

theorem embedding (i : ℕ) : IsEmbedding (level σ hi hπ i) := by
  refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_, injective σ hi hπ i⟩
  have hu := hπ.map (hi 0 i (Nat.zero_le _)).continuous
  let P := PairOfDefinition.ofIsPseudoUniformizer _ (isOpen_powerBoundedSubring _)
      IsUniform.isBounded_powerBoundedSubring hu (mem_powerBoundedSubring.mpr
        (IsPowerBounded.of_isTopologicallyNilpotent hu.isTopologicallyNilpotent))
  have h₁ := hu.hasBasis_nhds_zero P
  have h₂ := (basis σ hi hπ).comap (level σ hi hπ i)
  ext s
  rw [h₁.mem_iff, h₂.mem_iff]
  simp only [preimage, P, PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]

instance : IsUniform (Col σ hi hπ) := by
  apply isUniform_iff.mpr
  apply (isBounded_subring_of_hasBasis (basis σ hi hπ)).subset
  intro x hx
  obtain ⟨i, a, rfl⟩ := repr σ hi hπ x
  exact level_mem σ hi hπ i a (mem_powerBoundedSubring.mpr
    (ScottishTwentyOne.Gauss.reflects_power_bounded _ (embedding σ hi hπ i) hx))

/-- The separated completion of the normalized direct limit. -/
abbrev Limit := Completion (Col σ hi hπ)

def inclusion (i : ℕ) : A i →+* Limit σ hi hπ :=
  Completion.coeRingHom.comp (level σ hi hπ i)

omit [∀ i, IsUniform (A i)] in
theorem compatible (i j : ℕ) (h : i ≤ j) :
    (inclusion σ hi hπ j).comp (σ i j h) = inclusion σ hi hπ i :=
  RingHom.ext fun a ↦ congrArg (Completion.coeRingHom : Col σ hi hπ →+* _)
    (compat σ hi hπ i j h a)

omit [∀ i, IsUniform (A i)] in
theorem dense : Dense (⋃ i, Set.range (inclusion σ hi hπ i)) := by
  apply Dense.mono _ (show Dense (Set.range (Completion.coe' (α := Col σ hi hπ))) from
    Completion.denseRange_coe)
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, a, rfl⟩ := repr σ hi hπ x
  exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩

variable [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T0Space (A i)]

theorem closed (i : ℕ) : IsClosedEmbedding (inclusion σ hi hπ i) := by
  have he := AddMonoidHom.isUniformInducing_of_isInducing (embedding σ hi hπ i).isInducing
  exact ((Completion.isUniformInducing_coe _).comp he).isUniformEmbedding.isClosedEmbedding

/-- The topology on the finite stages suffices, without any norms. -/
theorem perfectoid_iff (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : A 0) ∨ (p : A 0) = 0) :
    IsPerfectoidTateRing p (Limit σ hi hπ) ↔ TraceCriterion p A σ := by
  apply perfectoid_iff_traceCriterion p A σ (inclusion σ hi hπ) (closed σ hi hπ)
    (fun i j h a ↦ DFunLike.congr_fun (compatible σ hi hπ i j h) a) (dense σ hi hπ)
  rw [← map_natCast (inclusion σ hi hπ 0)]
  exact hp.imp (fun h ↦ h.map _) (fun h ↦ by rw [h, map_zero])

/-- The adic spectrum of this completed union is the inverse limit of
the spectra of the stages, and every rational open descends. -/
theorem comparison :
    (∃ e : Space (Limit σ hi hπ) ≃ₜ
      Compatible σ (fun i j h ↦ (hi i j h).continuous),
      ∀ x i, (e x).val i = pull (inclusion σ hi hπ i) (closed σ hi hπ i).continuous x) ∧
    Descends (inclusion σ hi hπ) (fun i ↦ (closed σ hi hπ i).isEmbedding) :=
  ScottishTwentyOne.Tilde.comparison σ (fun i j h ↦ (hi i j h).continuous)
    (inclusion σ hi hπ) (fun i ↦ (closed σ hi hπ i).isEmbedding)
    (compatible σ hi hπ) (fun i a ↦ by
      rw [← mem_powerBoundedSubring, ← mem_powerBoundedSubring]
      exact pb_embedding (closed σ hi hπ i) a)
    (dense σ hi hπ)

end ScottishEighteen.Analytic
end
