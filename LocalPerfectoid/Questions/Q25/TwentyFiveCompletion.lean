module
public import LocalPerfectoid.Questions.Q25.TwentyFiveAnalytic
public import TauCeti.RingTheory.Huber.Completion.Uniform
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Completion of an isometric stationary tower

The ring is the separated completion of the algebraic direct limit, with the
multiplicative norm induced by any finite level. We construct the presentation
needed for the analytic criterion, including reflection of integrality.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Isometric
open TauCeti TauCeti.Huber UniformSpace

variable {A : Type*} [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] (f : A →+* A) (h : ∀ x, ‖f x‖ = ‖x‖)

/-- The algebraic direct limit, with its norm derived from the given isometry. -/
def Colim (f : A →+* A) (_ : ∀ x, ‖f x‖ = ‖x‖) := Tower f

instance : CommRing (Colim f h) := inferInstanceAs (CommRing (Tower f))

def level (n : ℕ) : A →+* Colim f h := DirectLimit.Ring.of _ (step f) n

omit [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
theorem repr (x : Colim f h) : ∃ n a, x = level f h n a :=
  DirectLimit.exists_eq_mk (step f) x

omit [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
theorem repr₂ (x y : Colim f h) : ∃ n a b, x = level f h n a ∧ y = level f h n b :=
  DirectLimit.exists_eq_mk₂ (step f) x y

omit [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
theorem adjacent (n : ℕ) (x : A) : level f h (n + 1) (f x) = level f h n x := by
  have e : step f n (n + 1) (Nat.le_succ n) = f := by simp [step]
  have ha : level f h (n + 1) (step f n (n + 1) (Nat.le_succ n) x) = level f h n x :=
    DirectLimit.Ring.of_f (G := fun _ : ℕ ↦ A) (f := step f) (Nat.le_succ n) x
  rwa [e] at ha

def size : Colim f h → ℝ :=
  DirectLimit.lift (step f) (fun _ ↦ (‖·‖ : A → ℝ)) (by
    intro i j _ x
    unfold step
    generalize j - i = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact ih.trans (h _).symm)

omit [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
theorem size_level (n : ℕ) (a : A) : size f h (level f h n a) = ‖a‖ := rfl

def absValue : AbsoluteValue (Colim f h) ℝ where
  toFun := size f h
  map_mul' x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := repr₂ f h x y
    rw [← map_mul, size_level, size_level, size_level, norm_mul]
  nonneg' x := by
    obtain ⟨i, a, rfl⟩ := repr f h x
    exact norm_nonneg a
  eq_zero' x := by
    constructor
    · obtain ⟨i, a, rfl⟩ := repr f h x
      rw [size_level, norm_eq_zero]
      rintro rfl
      rw [map_zero]
    · rintro rfl
      rw [← map_zero (level f h 0), size_level, norm_zero]
  add_le' x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := repr₂ f h x y
    rw [← map_add, size_level, size_level, size_level]
    exact norm_add_le a b

instance : NormedCommRing (Colim f h) :=
  { (absValue f h).toNormedRing with mul_comm := mul_comm }

omit [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
@[simp] theorem norm_level (i : ℕ) (a : A) : ‖level f h i a‖ = ‖a‖ := rfl

instance : NormMulClass (Colim f h) := ⟨fun x y ↦ map_mul (absValue f h) x y⟩

instance : NormOneClass (Colim f h) := ⟨by simpa using norm_level f h 0 1⟩

instance : IsUltrametricDist (Colim f h) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  obtain ⟨i, a, b, rfl, rfl⟩ := repr₂ f h x y
  rw [← map_add, norm_level, norm_level, norm_level]
  exact IsUltrametricDist.norm_add_le_max _ _

omit [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
theorem level_continuous (i : ℕ) : Continuous (level f h i) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_level]

instance : IsTateRing (Colim f h) := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨R, ho, hb⟩ := exists_isOpen_isBounded_subring (Colim f h)
  exact IsTateRing.of_isOpen_isBounded R ho hb (ha.map (level_continuous f h 0))

instance : IsUniform (Colim f h) := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := Colim f h)
  exact IsUniform.of_isPowMul ha fun x n _ ↦ norm_pow x n

theorem integral_iff (n : ℕ) (x : A) :
    IsPowerBounded (level f h n x) ↔ IsPowerBounded x := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hb := ha.map (level_continuous f h 0)
  rw [hb.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n),
    ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n), norm_level]

/-- The stationary transition on the ring of power-bounded elements. -/
def integral : powerBoundedSubring A →+* powerBoundedSubring A :=
  (f.comp (powerBoundedSubring A).subtype).codRestrict _ fun x ↦ by
    obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    rw [mem_powerBoundedSubring, RingHom.comp_apply]
    rw [ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n), h,
      ← ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n)]
    exact mem_powerBoundedSubring.mp x.property

/-- The completed direct limit with respect to the multiplicative norm. -/
abbrev Limit := Completion (Colim f h)

def inclusion (n : ℕ) : A →+* Limit f h := Completion.coeRingHom.comp (level f h n)

theorem presentation : Presentation (integral f h) (inclusion f h) where
  continuous n := (Completion.continuous_coe _).comp (level_continuous f h n)
  integral n x := by
    rw [mem_powerBoundedSubring, mem_powerBoundedSubring]
    exact isPowerBounded_completion_coe_iff.trans (integral_iff f h n x)
  transition n x := congrArg (Completion.coeRingHom : Colim f h →+* Limit f h) (adjacent f h n x)
  dense := by
    apply Dense.mono _
      (show Dense (Set.range (Completion.coe' (α := Colim f h))) from Completion.denseRange_coe)
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, a, rfl⟩ := repr f h x
    exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩

end ScottishTwentyFive.Isometric
