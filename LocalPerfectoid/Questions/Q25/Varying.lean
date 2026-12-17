module
public import LocalPerfectoid.Questions.Q25.PathCover
public import TauCeti.RingTheory.Huber.DirectLimit

/-! # Completing a varying tower with arbitrary transition maps

Use the images of the plus rings as a lattice in the algebraic colimit.
Even nonuniform finite stages and noninjective maps are allowed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter UniformSpace

open scoped Pointwise
variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

/-- The ring colimit equipped below with its analytic topology. -/
def Col (_S : ∀ i, Pair (A i)) (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (_hc : ∀ i j h, Continuous (σ i j h))
    (_hp : ∀ i j h, ∀ a ∈ (_S i).plus, σ i j h a ∈ (_S j).plus) (_hπ : IsPseudoUniformizer π) :=
  DirectLimit A σ

instance : CommRing (Col S σ hc hp hπ) := inferInstanceAs (CommRing (DirectLimit A σ))

def level (i : ℕ) : A i →+* Col S σ hc hp hπ := DirectLimit.Ring.of A σ i

theorem repr (x : Col S σ hc hp hπ) : ∃ i a, level S σ hc hp hπ i a = x := by
  obtain ⟨i, a, h⟩ := DirectLimit.exists_eq_mk σ x
  exact ⟨i, a, h.symm⟩

theorem compat (i j : ℕ) (h : i ≤ j) (a : A i) :
    level S σ hc hp hπ j (σ i j h a) = level S σ hc hp hπ i a :=
  DirectLimit.Ring.of_f (G := A) (f := σ) h a

theorem ker (i : ℕ) (a b : A i) (he : level S σ hc hp hπ i a = level S σ hc hp hπ i b) :
    ∃ j, ∃ h : i ≤ j, σ i j h a = σ i j h b := by
  obtain ⟨j, h, _, hj⟩ := Quotient.eq.mp he
  exact ⟨j, h, hj⟩

def lattice : Subring (Col S σ hc hp hπ) :=
  ⨆ i, ((S i).plus).map (level S σ hc hp hπ i)

theorem level_mem (i : ℕ) (a : A i) (ha : a ∈ (S i).plus) :
    level S σ hc hp hπ i a ∈ lattice S σ hc hp hπ :=
  le_iSup (fun j ↦ ((S j).plus).map (level S σ hc hp hπ j)) i
    (Subring.mem_map.mpr ⟨a, ha, rfl⟩)

theorem lattice_iff (x : Col S σ hc hp hπ) : x ∈ lattice S σ hc hp hπ ↔
    ∃ i, ∃ a ∈ (S i).plus, level S σ hc hp hπ i a = x := by
  have h : Monotone fun i ↦ ((S i).plus).map (level S σ hc hp hπ i) := by
    rintro i j hij _ ⟨a, ha, rfl⟩
    exact ⟨σ i j hij a, hp i j hij a ha, compat S σ hc hp hπ i j hij a⟩
  rw [lattice, Subring.mem_iSup_of_directed h.directed_le]
  rfl

def unit : lattice S σ hc hp hπ :=
  ⟨level S σ hc hp hπ 0 π, level_mem S σ hc hp hπ 0 _
  ((S 0).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent)⟩

instance : IsLocalization.Away (unit S σ hc hp hπ) (Col S σ hc hp hπ) :=
  TauCeti.Huber.DirectLimit.isLocalization_away (compat S σ hc hp hπ)
    hc (fun i ↦ (S i).plus)
    (fun i ↦ (S i).isRingOfIntegralElements.isOpen) (level_mem S σ hc hp hπ) hπ rfl
      (repr S σ hc hp hπ)

instance : UniformSpace (Col S σ hc hp hπ) := awayUniformSpace (unit S σ hc hp hπ) _
instance : IsUniformAddGroup (Col S σ hc hp hπ) :=
  isUniformAddGroup_awayUniformSpace (π := unit S σ hc hp hπ)
instance : IsTopologicalRing (Col S σ hc hp hπ) :=
  isTopologicalRing_awayTopology (π := unit S σ hc hp hπ)

theorem basis : (𝓝 (0 : Col S σ hc hp hπ)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ (awayNhd (unit S σ hc hp hπ) (Col S σ hc hp hπ) n : Set _)) :=
  hasBasis_nhds_zero_awayTopology

instance : IsTateRing (Col S σ hc hp hπ) := isTateRing_of_hasBasis (basis S σ hc hp hπ)

theorem level_cont (i : ℕ) : Continuous (level S σ hc hp hπ i) :=
  Huber.DirectLimit.continuous_of_hasBasis (compat S σ hc hp hπ) hc
    (fun i ↦ (S i).plus) (fun i ↦ (S i).isRingOfIntegralElements.isOpen)
    (level_mem S σ hc hp hπ) hπ rfl (basis S σ hc hp hπ) i

theorem isIntegral : IsRingOfIntegralElements (lattice S σ hc hp hπ) := by
  have : ∀ i, IsIntegrallyClosedIn (S i).plus (A i) :=
    fun i ↦ (S i).isRingOfIntegralElements.isIntegrallyClosedIn
  exact Huber.DirectLimit.isRingOfIntegralElements_of_hasBasis (compat S σ hc hp hπ) hc
    (fun i ↦ (S i).plus) (fun i ↦ (S i).isRingOfIntegralElements.isOpen)
    (level_mem S σ hc hp hπ) hπ rfl (basis S σ hc hp hπ)
    (repr S σ hc hp hπ) (ker S σ hc hp hπ)
    (fun x ↦ (lattice_iff S σ hc hp hπ x).mp) (fun i ↦ (S i).plus)
    (fun i _ hx ↦ (S i).isRingOfIntegralElements.isPowerBounded_of_mem hx) (fun _ ↦ le_rfl)
    hp (level_mem S σ hc hp hπ) (fun x ↦ (lattice_iff S σ hc hp hπ x).mp)

instance : IsUniform (Col S σ hc hp hπ) := by
  let B := Col S σ hc hp hπ
  obtain ⟨v, hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have hs := isBounded_subring_of_hasBasis (basis S σ hc hp hπ)
  apply isUniform_iff.mpr
  refine ((isBounded_singleton (↑hv.isUnit.unit⁻¹ : B)).mul hs).subset ?_
  intro x hx
  have ht : IsTopologicallyNilpotent (v * x) := by
    rw [mul_comm]
    exact IsPowerBounded.isTopologicallyNilpotent_mul hx hv.isTopologicallyNilpotent
  exact ⟨_, rfl, _, (isIntegral S σ hc hp hπ).mem_of_isTopologicallyNilpotent ht,
    hv.isUnit.unit.inv_mul_cancel_left x⟩

/-- The separated completion of the normalized direct limit. -/
abbrev Limit := Completion (Col S σ hc hp hπ)

def inclusion (i : ℕ) : A i →+* Limit S σ hc hp hπ :=
  Completion.coeRingHom.comp (level S σ hc hp hπ i)

theorem compatible (i j : ℕ) (h : i ≤ j) :
    (inclusion S σ hc hp hπ j).comp (σ i j h) = inclusion S σ hc hp hπ i :=
  RingHom.ext fun a ↦ congrArg (Completion.coeRingHom : Col S σ hc hp hπ →+* _)
    (compat S σ hc hp hπ i j h a)

theorem dense : Dense (⋃ i, Set.range (inclusion S σ hc hp hπ i)) := by
  apply Dense.mono _ (show Dense (Set.range (Completion.coe' (α := Col S σ hc hp hπ))) from
    Completion.denseRange_coe)
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, a, rfl⟩ := repr S σ hc hp hπ x
  exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩

end ScottishTwentyFive.Eventual.Varying
end
