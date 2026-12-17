module

public import LocalPerfectoid.Questions.Q21.TwentyOneCompletion

/-!
# Closed finite levels in the Gauss tower

At stage i we close the polynomials in the i-th coordinate for the norm
of the completed direct limit. This is the radius-one Gauss norm.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (c : K)
    [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

def stage (i : ℕ) : K[X] →+* B p c := Completion.coeRingHom.comp (level p c i)

theorem norm_stage (i : ℕ) (g : K[X]) : ‖stage p c i g‖ = gauss g :=
  (Completion.norm_coe _).trans (norm_level p c i g)

theorem stage_C (i : ℕ) (a : K) : stage p c i (C a) = scalar p c a := by
  rw [stage, RingHom.comp_apply, level_const]
  rfl

theorem stage_X (i : ℕ) : stage p c i X = Z p c i := rfl

theorem stage_adjacent (i : ℕ) (g : K[X]) :
    stage p c (i + 1) (g.comp (transition p c)) = stage p c i g := by
  rw [stage, RingHom.comp_apply, adjacent]
  rfl

def L (i : ℕ) : Subring (B p c) := (stage p c i).range.topologicalClosure

theorem L_mono : Monotone (L p c) := by
  apply monotone_nat_of_le_succ
  intro i
  apply Subring.topologicalClosure_mono
  rintro _ ⟨g, rfl⟩
  exact ⟨_, stage_adjacent p c i g⟩

theorem stage_mem (i : ℕ) (g : K[X]) : stage p c i g ∈ L p c i :=
  (stage p c i).range.le_topologicalClosure ⟨g, rfl⟩

theorem Z_mem (i : ℕ) : Z p c i ∈ L p c i := stage_mem p c i X

theorem scalar_mem (i : ℕ) (a : K) : scalar p c a ∈ L p c i := by
  rw [← stage_C p c i]
  exact stage_mem _ _ _ _

theorem L_closed (i : ℕ) : IsClosed (L p c i : Set (B p c)) :=
  (stage p c i).range.isClosed_topologicalClosure

scoped instance completeL (i : ℕ) : CompleteSpace (L p c i) :=
  (L_closed p c i).completeSpace_coe

def stageL (i : ℕ) : K[X] →+* L p c i := (stage p c i).codRestrict _ (stage_mem p c i)

theorem dense_stageL (i : ℕ) : DenseRange (stageL p c i) := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp
    (show (x : B p c) ∈ closure (Set.range (stage p c i)) from x.property) ε hε
  exact ⟨g, hg⟩

theorem dense_L : Dense (⋃ i, (L p c i : Set (B p c))) := by
  apply Completion.denseRange_coe.mono
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, g, rfl⟩ := repr p c a
  exact Set.mem_iUnion.mpr ⟨i, stage_mem p c i g⟩

scoped instance algL (i : ℕ) : Algebra K (L p c i) :=
  ((scalar p c).codRestrict _ (scalar_mem p c i)).toAlgebra

scoped instance normAlgL (i : ℕ) : NormedAlgebra K (L p c i) where
  norm_smul_le a x := by
    rw [Algebra.smul_def]
    change ‖scalar p c a * (x : B p c)‖ ≤ ‖a‖ * ‖(x : B p c)‖
    rw [norm_mul, norm_scalar]

scoped instance tateL (i : ℕ) : IsTateRing (L p c i) := IsTateRing.of_normedAlgebra K _

/-- The initial coordinate belongs to every level. -/
def first (i : ℕ) : L p c i := ⟨Z p c 0, L_mono p c (Nat.zero_le i) (Z_mem p c 0)⟩

/-- The finite level after pullback across t ↦ t^(p+1). -/
abbrev D (i : ℕ) := Ramified p (first p c i)

end ScottishTwentyOne.Gauss
