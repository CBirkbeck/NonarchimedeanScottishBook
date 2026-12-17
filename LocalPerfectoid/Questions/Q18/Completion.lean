module

public import LocalPerfectoid.Questions.Q18.EighteenTower
public import TauCeti.RingTheory.Huber.Completion.Uniform
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Algebra.Colimit.Ring
public import TauCeti.Analysis.Normed.Field.Completion

/-! # A canonical target for the trace criterion

The levels can be different and can have zero divisors. Only the finite
level norms need to be power multiplicative. -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Tower
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace

variable {A : ℕ → Type} [∀ i, NormedCommRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hs : ∀ i j h, Isometry (σ i j h))

/-- The isometric system determines a norm on the algebraic colimit. -/
def Colim (_hs : ∀ i j h, Isometry (σ i j h)) := DirectLimit A σ

instance : CommRing (Colim σ hs) := inferInstanceAs (CommRing (DirectLimit A σ))

def level (i : ℕ) : A i →+* Colim σ hs := DirectLimit.Ring.of A σ i

theorem repr (x : Colim σ hs) : ∃ i a, x = level σ hs i a :=
  DirectLimit.exists_eq_mk σ x

theorem repr₂ (x y : Colim σ hs) : ∃ i a b, x = level σ hs i a ∧ y = level σ hs i b :=
  DirectLimit.exists_eq_mk₂ σ x y

def size : Colim σ hs → ℝ :=
  DirectLimit.lift σ (fun i ↦ (‖·‖ : A i → ℝ)) (by
    intro i j h x
    exact ((hs i j h).norm_map_of_map_zero (map_zero _) x).symm)

theorem size_level (i : ℕ) (a : A i) : size σ hs (level σ hs i a) = ‖a‖ := rfl

def ringNorm : RingNorm (Colim σ hs) where
  toFun := size σ hs
  map_zero' := by rw [← map_zero (level σ hs 0), size_level, norm_zero]
  eq_zero_of_map_eq_zero' x hx := by
    obtain ⟨i, a, rfl⟩ := repr σ hs x
    rw [size_level, norm_eq_zero] at hx
    rw [hx, map_zero]
  mul_le' x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := repr₂ σ hs x y
    rw [← map_mul, size_level, size_level, size_level]
    exact norm_mul_le a b
  add_le' x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := repr₂ σ hs x y
    rw [← map_add, size_level, size_level, size_level]
    exact norm_add_le a b
  neg' x := by
    obtain ⟨i, a, rfl⟩ := repr σ hs x
    rw [← map_neg, size_level, size_level, norm_neg]

instance : NormedCommRing (Colim σ hs) :=
  { (ringNorm σ hs).toNormedRing with mul_comm := mul_comm }

@[simp] theorem norm_level (i : ℕ) (a : A i) : ‖level σ hs i a‖ = ‖a‖ := rfl

theorem isometry_level (i : ℕ) : Isometry (level σ hs i) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_level]

/-- Separated completion, with no target ring or presentation as input. -/
abbrev Limit := Completion (Colim σ hs)

def inclusion (i : ℕ) : A i →+* Limit σ hs := Completion.coeRingHom.comp (level σ hs i)

theorem isometry_inclusion (i : ℕ) : Isometry (inclusion σ hs i) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact Completion.norm_coe (level σ hs i (x - y))

theorem compatible (i j : ℕ) (h : i ≤ j) (x : A i) :
    inclusion σ hs j (σ i j h x) = inclusion σ hs i x :=
  congrArg (Completion.coeRingHom : Colim σ hs →+* Limit σ hs)
    (show level σ hs j (σ i j h x) = level σ hs i x from
      DirectLimit.Ring.of_f (G := A) (f := σ) h x)

theorem dense : Dense (⋃ i, Set.range (inclusion σ hs i)) := by
  apply Dense.mono _ (show Dense (Set.range (Completion.coe' (α := Colim σ hs))) from
    Completion.denseRange_coe)
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, a, rfl⟩ := repr σ hs x
  exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩

variable [∀ i, IsUltrametricDist (A i)] [∀ i, IsTateRing (A i)]

instance : IsUltrametricDist (Colim σ hs) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  obtain ⟨i, a, b, rfl, rfl⟩ := repr₂ σ hs x y
  rw [← map_add, norm_level, norm_level, norm_level]
  exact IsUltrametricDist.norm_add_le_max _ _

instance : IsTateRing (Colim σ hs) := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A 0)
  obtain ⟨R, ho, hb⟩ := exists_isOpen_isBounded_subring (Colim σ hs)
  exact IsTateRing.of_isOpen_isBounded R ho hb (ha.map (isometry_level σ hs 0).continuous)

/-- The perfectoidness of the completed tower is tested entirely at finite levels. -/
theorem perfectoid_iff [∀ i, CompleteSpace (A i)] (p : ℕ) [Fact p.Prime]
    (hA : ∀ i, IsPowMul (‖·‖ : A i → ℝ)) {K : Type} [Field K] (f : K →+* A 0) :
    IsPerfectoidTateRing p (Limit σ hs) ↔ TraceCriterion p A σ :=
  perfectoid_iff_spectral p A σ hA ((inclusion σ hs 0).comp f) (inclusion σ hs)
    (isometry_inclusion σ hs) (compatible σ hs) (dense σ hs)

end ScottishEighteen.Tower
end
