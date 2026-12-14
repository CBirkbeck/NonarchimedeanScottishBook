module

public import LocalPerfectoid.Questions.Q11.ElevenResidue
public import TauCeti.RingTheory.Affinoid.Subdomain.Laurent

@[expose] public section

/-!
# Problem 11. The disc over the larger field

The functions Fₙ are Y Z ∏_{i=1}^n (Z^i-1). Their absolute values are decreasing on
the bidisc. On the slice Y=y of radius r=|y|, their absolute values eventually
drop below r at each classical point. Each individual supremum is still r.
-/

open TauCeti TauCeti.Huber Filter Topology
open scoped NormedField Valued

namespace ScottishEleven

def products {A : Type*} [CommRing A] (Y Z : A) : ℕ → A
  | 0 => Y * Z
  | n + 1 => products Y Z n * (Z ^ (n+1) - 1)

theorem map_products {A B : Type*} [CommRing A] [CommRing B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (f : F) (Y Z : A) (n : ℕ) :
    f (products Y Z n) = products (f Y) (f Z) n := by
  induction n with
  | zero => simp only [products, map_mul]
  | succ n ih => simp only [products, map_mul, ih, map_sub, map_pow, map_one]

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A]

theorem products_anti (hA : IsAffinoidAlgebra K A) (Y Z : A) (x : MaximalSpectrum A)
    (hZ : pointNorm K x Z ≤ 1) : Antitone fun n ↦ pointNorm K x (products Y Z n) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [products, hA.pointNorm_mul]
  apply mul_le_of_le_one_right (pointNorm_nonneg _)
  rw [sub_eq_add_neg]
  refine (hA.pointNorm_add_le x _ _).trans ?_
  rw [x.pointNorm_pow, x.pointNorm_neg, pointNorm_one]
  exact max_le (pow_le_one₀ (pointNorm_nonneg _) hZ) le_rfl

theorem products_le (hA : IsAffinoidAlgebra K A) (Y Z : A) (x : MaximalSpectrum A)
    (hZ : pointNorm K x Z ≤ 1) (n : ℕ) : pointNorm K x (products Y Z n) ≤ pointNorm K x Y := by
  refine (products_anti hA Y Z x hZ (Nat.zero_le n)).trans ?_
  change pointNorm K x (products Y Z 0) ≤ _
  rw [products, hA.pointNorm_mul]
  exact mul_le_of_le_one_right (pointNorm_nonneg _) hZ

variable {r : ℝ}

/-- Every classical point of the slice lies over some chart. -/
theorem slice_cover [Finite 𝓀[K]] (hA : IsAffinoidAlgebra K A) (I : Intervals r)
    (hr : 0 < r) (Y Z : A) (x : MaximalSpectrum A)
    (hY : pointNorm K x Y = r) (hZ : pointNorm K x Z ≤ 1) :
    ∃ n, x ∈ region K I Y (products Y Z) n := by
  obtain ⟨m,hm⟩ : ∃ m, pointNorm K x (products Y Z m) < r := by
    rcases hZ.lt_or_eq with h|h
    · refine ⟨0,?_⟩
      rw [products, hA.pointNorm_mul, hY]
      exact mul_lt_of_lt_one_right hr h
    obtain ⟨m,hm⟩ := torsion_at_point hA x Z h
    refine ⟨m+1,?_⟩
    rw [products, hA.pointNorm_mul]
    have hle := (products_le hA Y Z x hZ m).trans_eq hY
    exact (mul_le_mul_of_nonneg_right hle (pointNorm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right hr hm)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop m).and
    (I.left.eventually (lt_mem_nhds hm))).exists
  exact ⟨n,(I.lower n).le.trans_eq hY.symm, hY.le.trans (I.upper n).le,
    (products_anti hA Y Z x hZ hn).trans (le_of_lt hn')⟩

/-- Closed d-dimensional polydisc algebra. -/
abbrev Disc (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) :=
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)

noncomputable def coord (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ} (i : Fin d) : Disc K d :=
  ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩

variable {d : ℕ}

omit [CompleteSpace K] in
@[simp] theorem norm_coord (i : Fin d) : ‖coord K i‖ = 1 :=
  _root_.MvPowerSeries.norm_X i

theorem point_coord_le (x : MaximalSpectrum (Disc K d)) (i : Fin d) :
    pointNorm K x (coord K i) ≤ 1 :=
  (isAffinoidAlgebra_tate.pointNorm_le_norm x _).trans (norm_coord i).le

omit [CompleteSpace K] in
private theorem norm_factor (i : Fin d) (n : ℕ) : ‖coord K i ^ (n+1) - 1‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    simp [norm_pow]
  · have h := _root_.MvPowerSeries.norm_constantCoeff_le (coord K i ^ (n+1) - 1)
    simpa [coord] using h

omit [CompleteSpace K] in
theorem norm_products (y : K) (i : Fin d) (n : ℕ) :
    ‖products (algebraMap K (Disc K d) y) (coord K i) n‖ = ‖y‖ := by
  induction n with
  | zero => rw [products, norm_mul, norm_coord, mul_one, norm_algebraMap']
  | succ n ih => rw [products, norm_mul, ih, norm_factor, mul_one]

/-- On the slice no finite initial segment covers, by maximum modulus. -/
theorem slice_escape (y : K) (I : Intervals ‖y‖) (i : Fin d) (N : ℕ) :
    ∃ x, ∀ n ≤ N, x ∉ region K I (algebraMap K (Disc K d) y)
      (products (algebraMap K (Disc K d) y) (coord K i)) n := by
  let Y := algebraMap K (Disc K d) y
  obtain ⟨x,hx⟩ := isAffinoidAlgebra_tate.exists_pointNorm_eq_supSeminorm
    (K := K) (products Y (coord K i) N)
  rw [TauCeti.MvPowerSeries.supSeminorm_eq_norm, norm_products] at hx
  refine ⟨x,fun n hn h ↦ (I.lower n).not_ge ?_⟩
  exact hx.ge.trans ((products_anti isAffinoidAlgebra_tate Y (coord K i) x
    (point_coord_le x i) hn).trans h.2.2)

end ScottishEleven
