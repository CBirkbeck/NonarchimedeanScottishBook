module
public import LocalPerfectoid.Questions.Q36.Density

/-! # Limits of isometries and a uniform lower bound for the parameter distance -/

@[expose] public section
noncomputable section
open Filter Topology Polynomial

namespace ScottishBookTame

variable {K : Type} [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
private theorem map_row {L : Type} [NormedField L] [CharP L p]
    (f : K →+* L) {m : ℕ} (A : Fin m → Fin m → ZMod p) (j : Fin m) (x : K) :
    f (row p A j x) = row p A j (f x) := by
  have h (z : ZMod p) : f (ZMod.castHom (dvd_refl p) K z) = ZMod.castHom (dvd_refl p) L z :=
    DFunLike.congr_fun (RingHom.ext_zmod (f.comp (ZMod.castHom (dvd_refl p) K)) _) z
  simp only [row, _root_.map_sum, _root_.map_mul, _root_.map_pow, h]

private theorem norm_eq (e : K ≃+* K) (he : Isometry e) (z : K) : ‖e z‖ = ‖z‖ := by
  simpa using he.dist_eq z 0

variable [IsUltrametricDist K] [IsAlgClosed K] (t : K)

section

variable {x y : ℕ → K} {u : K} (hlim : Tendsto x atTop (𝓝 u))
    (e : ℕ → K ≃+* K) (he : ∀ n, Isometry (e n))
    (hex : ∀ n, e n t = x n) (hey : ∀ n, e n (y n) = t)
    {r : ℝ} (hr : 0 < r)
    (havoid : ∀ a : K, IsAlgebraic (Subfield.closure ({t} : Set K)) a →
      ∀ᶠ n in atTop, r ≤ ‖y n - a‖)

include hlim e he hex hey hr havoid in
/-- Every finite strict test at the avoidance radius fails at the limit.
The table fixes a single polynomial over the original parameter field. -/
theorem limit_fails (m : ℕ) : ¬ Passes p t u r m := by
  rintro ⟨A, i, hA⟩
  have hc (j : Fin m) : Continuous (fun v : K ↦ row p A j v) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_id.pow _)
  have ho : IsOpen {v : K | ‖∑ j : Fin m, row p A j v * t ^ (p ^ (j : ℕ))‖ <
      ‖row p A i v‖ * r ^ (p ^ (i : ℕ))} :=
    isOpen_lt (continuous_finsetSum _ fun j _ ↦ (hc j).mul continuous_const).norm
      ((hc i).norm.mul continuous_const)
  have hpull (n : ℕ) (z : K) : ‖(e n).symm z‖ = ‖z‖ := by
    simpa using (norm_eq _ (he n) ((e n).symm z)).symm
  have heq (n : ℕ) (j : Fin m) : (e n).symm (row p A j (x n)) = row p A j t := by
    change (e n).symm.toRingHom _ = _
    rw [map_row]
    simp [← hex n]
  have ht (n : ℕ) : (e n).symm t = y n := (e n).symm_apply_eq.mpr (hey n).symm
  have htest : ∀ᶠ n in atTop, ‖∑ j : Fin m, row p A j t * y n ^ (p ^ (j : ℕ))‖ <
      ‖row p A i t‖ * r ^ (p ^ (i : ℕ)) := by
    filter_upwards [hlim.eventually (ho.mem_nhds hA)] with n hn
    change ‖∑ j : Fin m, row p A j (x n) * t ^ (p ^ (j : ℕ))‖ <
      ‖row p A i (x n)‖ * r ^ (p ^ (i : ℕ)) at hn
    rw [← hpull n, ← hpull n (row p A i (x n))] at hn
    simpa only [_root_.map_sum, _root_.map_mul, _root_.map_pow, heq n, ht n] using hn
  let E := Subfield.closure ({t} : Set K)
  let v : E := ⟨t, Subfield.subset_closure rfl⟩
  let P : E[X] := ∑ j : Fin m, C (row p A j v) * X ^ (p ^ (j : ℕ))
  let Q := P.map (algebraMap E K)
  have hQ : Q = ∑ j : Fin m, C (row p A j t) * X ^ (p ^ (j : ℕ)) := by
    simp only [Q, P, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, map_row]
    rfl
  have hval (z : K) : Q.eval z = ∑ j : Fin m, row p A j t * z ^ (p ^ (j : ℕ)) := by
    simp only [hQ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hcoeff (z : K) : (taylor z Q).coeff (p ^ (i : ℕ)) = row p A i t := by
    have hpos := (pow_pos (Fact.out : p.Prime).pos i.val).ne'
    simp only [hQ, _root_.map_sum, finsetSum_coeff, taylor_mul, taylor_C, taylor_X_pow,
      add_pow_char_pow, mul_add, coeff_add, coeff_C_mul_X_pow, ← C_pow, ← C_mul,
      coeff_C_of_ne_zero hpos, add_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left rfl]
    exact fun j _ hji ↦ ite_eq_right fun h ↦ hji (Fin.ext
      (Nat.pow_right_injective (Fact.out : p.Prime).two_le h.symm))
  have hne : Q ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := htest.exists
    rw [← hcoeff 0, he, _root_.map_zero, coeff_zero, norm_zero, zero_mul] at hn
    exact (norm_nonneg _).not_gt hn
  have hP : P ≠ 0 := fun h ↦ hne (by simp [Q, h])
  have hevent : ∀ᶠ n in atTop, ∀ a ∈ {z | Q.IsRoot z}, r ≤ ‖y n - a‖ := by
    apply (eventually_all_finite (finite_setOfPred_isRoot hne)).mpr
    intro a ha
    apply havoid
    refine ⟨P, hP, ?_⟩
    rw [← eval_map_algebraMap]
    exact ha
  obtain ⟨n, hn, hroots⟩ := (htest.and hevent).exists
  obtain ⟨a, ha, hnear⟩ := (near_root_iff Q hne (y n) hr).mpr
    ⟨p ^ (i : ℕ), pow_pos (Fact.out : p.Prime).pos _, by rw [hcoeff, hval]; exact hn⟩
  exact (hroots a ha).not_gt hnear

include p hlim e he hex hey hr havoid in
theorem limit_distance :
    r ≤ Metric.infDist t {a : K | IsAlgebraic (Subfield.closure ({u} : Set K)) a} := by
  rw [Metric.le_infDist ⟨0, isAlgebraic_zero⟩]
  intro z hz
  by_contra! h
  obtain ⟨m, hm⟩ := (eventually_passes p t u hr ⟨z, hz, h⟩).exists
  exact limit_fails p t hlim e he hex hey hr havoid m hm

end

section

variable (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    {x y : ℕ → K} {u : K} (hlim : Tendsto x atTop (𝓝 u))
    (e : ℕ → K ≃+* K) (he : ∀ n, Isometry (e n))
    (hex : ∀ n, e n t = x n) (hey : ∀ n, e n (y n) = t)
    {r : ℝ} (hr : 0 < r)
    (havoid : ∀ a : K, IsAlgebraic (Subfield.closure ({t} : Set K)) a →
      ∀ᶠ n in atTop, r ≤ ‖y n - a‖)

include ht ht' hlim e he hex hey hr havoid in
theorem limit_not_good : u ∉ goodParameters p t := by
  rw [mem_good_iff p t ht ht', Metric.mem_closure_iff]
  intro h
  obtain ⟨m, hm⟩ := (eventually_passes p t u hr (h r hr)).exists
  exact limit_fails p t hlim e he hex hey hr havoid m hm

end

section

variable [CompleteSpace K] (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})
    {x y : ℕ → K} {u : K} (hlim : Tendsto x atTop (𝓝 u))
    (e : ℕ → K ≃+* K) (he : ∀ n, Isometry (e n))
    (hex : ∀ n, e n t = x n) (hey : ∀ n, e n (y n) = t)
    {r : ℝ} (hr : 0 < r)
    (havoid : ∀ a : K, IsAlgebraic (Subfield.closure ({t} : Set K)) a →
      ∀ᶠ n in atTop, r ≤ ‖y n - a‖)

include p ht ht' hd hlim e he hex hey hr havoid in
/-- A proper isometric substitution with quantitative separation from the image. -/
theorem isometry_of_limit :
    ∃ g : K →+* K, Isometry g ∧ ¬ Function.Surjective g ∧ g t = u ∧
      r ≤ Metric.infDist t (g.fieldRange : Set K) := by
  have hu : ‖u‖ = ‖t‖ := by
    refine tendsto_nhds_unique hlim.norm ?_
    have h (n : ℕ) : ‖x n‖ = ‖t‖ := by rw [← hex n, norm_eq _ (he n)]
    change Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖t‖)
    rw [funext h]
    exact tendsto_const_nhds
  obtain ⟨g, hg, hgt⟩ := exists_substitution p t u ht ht' hu hd
  refine ⟨g, hg, ?_, hgt, ?_⟩
  · intro hs
    have h := (good_iff_bijective p t ht ht' hd g hg.continuous).mpr ⟨g.injective, hs⟩
    rw [hgt] at h
    exact limit_not_good p t ht ht' hlim e he hex hey hr havoid h
  rw [fieldRange_eq_closure_alg g hg.continuous ht ht' hd, hgt, Metric.infDist_closure]
  exact limit_distance p t hlim e he hex hey hr havoid

include p ht ht' hd hlim e he hex hey hr havoid in
theorem proper_of_limit :
    ∃ g : K →+* K, Continuous g ∧ ¬ Function.Surjective g ∧ g t = u := by
  obtain ⟨g, hg, hs, ht, -⟩ := isometry_of_limit p t ht ht' hd hlim e he hex hey hr havoid
  exact ⟨g, hg.continuous, hs, ht⟩

end

end ScottishBookTame
end
