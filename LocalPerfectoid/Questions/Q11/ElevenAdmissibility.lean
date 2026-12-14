module

public import LocalPerfectoid.Questions.Q11.ElevenLaurent
public import LocalPerfectoid.Questions.Q11.ElevenField

@[expose] public section

/-!
# Problem 11. Failure of the classical affinoid test after scalar extension

All test objects are arbitrary strict affinoids. Every algebra homomorphism
from the polydisc algebra is included. Scalar extension is coefficientwise
on the Laurent presentations, including the intersections.
-/

open TauCeti TauCeti.Huber
open scoped NormedField Valued

namespace ScottishEleven

noncomputable section

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ}

/-- The classical admissibility test for a countable family of Laurent charts
on an affinoid polydisc. Every finite subset of the indices is bounded. -/
def AffinoidTest (C : ℕ → Chart K d) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
    (φ : Disc K d →ₐ[K] B),
    (∀ x, ∃ n, hB.maximalSpectrumComap φ x ∈ (C n).points) →
    ∃ N, ∀ x, ∃ n ≤ N, hB.maximalSpectrumComap φ x ∈ (C n).points

variable {r : ℝ} {B : Type u} [CommRing B] [Algebra K B]

theorem in_bidiscRegion (hB : IsAffinoidAlgebra K B) (φ : Disc K 2 →ₐ[K] B)
    (x : MaximalSpectrum B) (I : Intervals r) (n : ℕ) :
    hB.maximalSpectrumComap φ x ∈ bidiscRegion K I n ↔
      x ∈ region K I (φ (coord K 0)) (products (φ (coord K 0)) (φ (coord K 1))) n := by
  simp only [bidiscRegion, region, Set.mem_ofPred_eq, hB.pointNorm_maximalSpectrumComap,
    map_products]

/-- The original Laurent family passes every affinoid test over its ground field. -/
theorem passes (I : Intervals r) (hr : 0 < r) (hi : ¬ StrictRadius K r)
    {C : ℕ → Chart K 2} (hC : ∀ n, (C n).points = bidiscRegion K I n) : AffinoidTest C := by
  intro R _ _ hR φ
  have hZ (x : MaximalSpectrum R) : pointNorm K x (φ (coord K 1)) ≤ 1 := by
    rw [← hR.pointNorm_maximalSpectrumComap]
    exact point_coord_le _ _
  simp only [hC, in_bidiscRegion]
  exact finite_cover hR I hr hi _ _
    (fun n x ↦ products_le hR _ _ x (hZ x) n)
    (fun x ↦ products_anti hR _ _ x (hZ x))

def sliceCoords (y : K) : Fin 2 → Disc K 1 :=
  ![algebraMap K (Disc K 1) y, coord K 0]

omit [CompleteSpace K] in
theorem slice_bounded (y : K) (hy : ‖y‖ ≤ 1) (i : Fin 2) :
    IsPowerBounded (sliceCoords y i) := by
  apply IsPowerBounded.of_norm_le_one
  fin_cases i <;> simp [sliceCoords, norm_algebraMap', hy]

/-- The map of Tate algebras defining the slice Y=y. -/
def sliceMap (y : K) (hy : ‖y‖ ≤ 1) : Disc K 2 →ₐ[K] Disc K 1 :=
  isAffinoidAlgebra_self.restrictedLift isAffinoidAlgebra_tate
    (Algebra.ofId K (Disc K 1)) (slice_bounded y hy)

private theorem sliceMap_coord (y : K) (hy : ‖y‖ ≤ 1) (i : Fin 2) :
    sliceMap y hy (coord K i) = sliceCoords y i :=
  isAffinoidAlgebra_self.restrictedLift_X isAffinoidAlgebra_tate
    (Algebra.ofId K (Disc K 1)) (slice_bounded y hy) i

/-- The extended family fails the test on the specific affinoid map Y=y. -/
theorem fails [Finite 𝓀[K]] (y : K) (hy : 0 < ‖y‖) (hy' : ‖y‖ ≤ 1) (I : Intervals ‖y‖)
    {C : ℕ → Chart K 2} (hC : ∀ n, (C n).points = bidiscRegion K I n) :
    ¬ AffinoidTest C := by
  intro h
  specialize h (Disc K 1) isAffinoidAlgebra_tate (sliceMap y hy')
  simp only [hC, in_bidiscRegion, sliceMap_coord, sliceCoords,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨N,hN⟩ := h fun x ↦ slice_cover isAffinoidAlgebra_tate I hy _ _ x
    (pointNorm_algebraMap y) (point_coord_le _ _)
  obtain ⟨x,hx⟩ := slice_escape y I (0 : Fin 1) N
  obtain ⟨n,hn,hn'⟩ := hN x
  exact hx n hn hn'

/-- The counterexample in the language of classical affinoid tests. -/
theorem counterexample :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      AffinoidTest C ∧ ¬ AffinoidTest (fun n ↦ (C n).baseChange L) := by
  obtain ⟨K,_,_,_,L,_,_,_,_,y,_,hy,hy',hi⟩ := exists_extension
  obtain ⟨I,hI⟩ := exists_intervals K hy
  choose C hC hCL using exists_chart L I hI
  have hi' : ¬ StrictRadius K ‖y‖ := by
    rintro ⟨_,m,hm,c,hc⟩
    exact hi m hm c hc
  exact ⟨K,inferInstance,inferInstance,inferInstance,L,inferInstance,inferInstance,
    inferInstance,inferInstance,C,passes I hy hi' hC,fails y hy hy'.le I hCL⟩

end
end ScottishEleven
