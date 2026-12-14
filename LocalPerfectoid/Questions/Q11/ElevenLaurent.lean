module

public import LocalPerfectoid.Questions.Q11.ElevenDisc
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map

@[expose] public section

/-!
# Problem 11. Laurent presentations on a polydisc

We keep the equations over the ground field and extend their coefficients using
the coefficientwise map of Tate algebras. Every chart and every pairwise
intersection is represented by its Laurent fraction algebra.
-/

open TauCeti

namespace ScottishEleven

noncomputable section

universe u

/-- A presentation of a classical Laurent chart in the closed polydisc. -/
structure Chart (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) where
  r : ℕ
  s : ℕ
  f : Fin r → Disc K d
  g : Fin s → Disc K d

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ}

namespace Chart

def points (C : Chart K d) := laurentDomain K C.f C.g

def inter (C D : Chart K d) : Chart K d :=
  ⟨C.r + D.r,C.s + D.s,Fin.append C.f D.f,Fin.append C.g D.g⟩

theorem points_inter (C D : Chart K d) :
    (C.inter D).points = C.points ∩ D.points :=
  laurentDomain_append C.f C.g D.f D.g

abbrev Ring (C : Chart K d) := LaurentFraction C.f C.g

def inclusion (C : Chart K d) : Disc K d →ₐ[K] C.Ring :=
  IsScalarTower.toAlgHom K _ _

theorem subdomain [CompleteSpace K] (C : Chart K d) :
    IsAffinoidSubdomainMap C.inclusion C.points :=
  LaurentFraction.isAffinoidSubdomainMap isAffinoidAlgebra_tate

theorem subdomain_inter [CompleteSpace K] (C D : Chart K d) :
    IsAffinoidSubdomainMap (C.inter D).inclusion (C.points ∩ D.points) :=
  C.points_inter D ▸ (C.inter D).subdomain

variable (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]

/-- Coefficientwise extension on a Tate algebra. -/
def coeffMap : Disc K d →+* Disc L d :=
  TauCeti.MvPowerSeries.restrictedMapOfContinuous (continuous_algebraMap K L)

theorem coeffMap_coord (i : Fin d) :
    coeffMap L (coord K i) = coord L i :=
  TauCeti.MvPowerSeries.restrictedMapOfContinuous_X _ _

theorem coeffMap_scalar (a : K) (f : Disc K d) :
    coeffMap L (a • f) = algebraMap K L a • coeffMap L f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * coeffMap L f)
    (TauCeti.MvPowerSeries.restrictedMapOfContinuous_algebraMap (continuous_algebraMap K L) a)

/-- Scalar extension of a Laurent presentation. -/
def baseChange (C : Chart K d) : Chart L d :=
  ⟨C.r,C.s,coeffMap L ∘ C.f,coeffMap L ∘ C.g⟩

theorem baseChange_inter (C D : Chart K d) :
    (C.inter D).baseChange L = (C.baseChange L).inter (D.baseChange L) := by
  unfold baseChange inter
  congr 1 <;> funext i <;> cases i using Fin.addCases <;> simp

end Chart

variable {t : ℝ}

private theorem upper_radius {m : ℕ} (ht : 0 < t) (hm : m ≠ 0) {a : K} (ha : t ^ m = ‖a‖)
    (x : MaximalSpectrum (Disc K d)) (f : Disc K d) :
    pointNorm K x (a⁻¹ • f ^ m) ≤ 1 ↔ pointNorm K x f ≤ t := by
  rw [x.pointNorm_smul, x.pointNorm_pow, norm_inv, ← ha, inv_mul_le_one₀ (pow_pos ht m),
    pow_le_pow_iff_left₀ (pointNorm_nonneg _) ht.le hm]

private theorem lower_radius {m : ℕ} (ht : 0 < t) (hm : m ≠ 0) {a : K} (ha : t ^ m = ‖a‖)
    (x : MaximalSpectrum (Disc K d)) (f : Disc K d) :
    1 ≤ pointNorm K x (a⁻¹ • f ^ m) ↔ t ≤ pointNorm K x f := by
  rw [x.pointNorm_smul, x.pointNorm_pow, norm_inv, ← ha, one_le_inv_mul₀ (pow_pos ht m),
    pow_le_pow_iff_left₀ ht.le (pointNorm_nonneg _) hm]

/-- The region on the actual two-variable Tate algebra. -/
def bidiscRegion (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (I : Intervals t) (n : ℕ) : Set (MaximalSpectrum (Disc K 2)) :=
  region K I (coord K 0) (products (coord K 0) (coord K 1)) n

variable (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]

/-- Clearing denominators simultaneously gives equations over K and their
coefficientwise extensions over L. -/
theorem exists_chart (I : Intervals t) (hI : I.Strict K) (n : ℕ) :
    ∃ C : Chart K 2, C.points = bidiscRegion K I n ∧
      (C.baseChange L).points = bidiscRegion L I n := by
  obtain ⟨⟨ha,i,hi,a,ha'⟩,⟨hb,j,hj,b,hb'⟩⟩ := hI n
  let Y : Disc K 2 := coord K 0
  let Z : Disc K 2 := coord K 1
  let f : Fin 2 → Disc K 2 := ![b⁻¹ • Y ^ j, a⁻¹ • products Y Z n ^ i]
  let g : Fin 1 → Disc K 2 := fun _ ↦ a⁻¹ • Y ^ i
  refine ⟨⟨2,1,f,g⟩, ?_, ?_⟩
  · ext x
    simp only [Chart.points, mem_laurentDomain, Fin.forall_fin_two, Fin.forall_fin_one,
      f, g, Matrix.cons_val_zero, Matrix.cons_val_one, upper_radius hb hj hb',
      upper_radius ha hi ha', lower_radius ha hi ha', bidiscRegion, region,
      Set.mem_ofPred_eq, Y, Z, and_comm]
  · have haL : I.a n ^ i = ‖algebraMap K L a‖ := ha'.trans (norm_algebraMap' L a).symm
    have hbL : I.b n ^ j = ‖algebraMap K L b‖ := hb'.trans (norm_algebraMap' L b).symm
    ext x
    simp only [Chart.baseChange, Chart.points, mem_laurentDomain, Fin.forall_fin_two,
      Fin.forall_fin_one, Function.comp_apply, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Y, Z, Chart.coeffMap_scalar, map_inv₀, map_pow, map_products, Chart.coeffMap_coord,
      upper_radius hb hj hbL, upper_radius ha hi haL, lower_radius ha hi haL,
      bidiscRegion, region, Set.mem_ofPred_eq, and_comm]

end
end ScottishEleven
