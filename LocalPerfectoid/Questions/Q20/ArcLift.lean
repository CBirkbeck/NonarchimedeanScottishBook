module

public import LocalPerfectoid.Questions.Q20.DenseSquare
public import LocalPerfectoid.Questions.Q20.Necessary
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic.LinearCombination

/-! # Formal lifting at a maximal point of a perfectoid Tate ring

The target is purely algebraic. Every series used in the proof is summed
in the base. To control an image in the target one must factor powers
from the entire tail before mapping it.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B]
local notation "j" => algebraMap A B

section
variable {r : ℕ} (f : (Fin r → A) →ₗ[A] B) (h : A)
    (happrox : ∀ _n : ℕ, ∀ U ∈ 𝓝 (0 : A), ∀ b : B,
      ∃ c : Fin r → A, (∀ i, c i ∈ U) ∧ ∃ w : B, (algebraMap A B h) * b = f c +
      (algebraMap A B h) ^ 2 * w)
    (hsep : ∀ x : B, (∀ n : ℕ, (algebraMap A B h) ^ n ∣ x) → x = 0)

include happrox hsep in
private lemma arc_sum (b : B) : ∃ c, f c = j h * b := by
  have : (𝓝 (0 : A)).IsCountablyGenerated := by infer_instance
  obtain ⟨U, hU⟩ := (𝓝 (0 : A)).exists_antitone_basis
  let V (n : ℕ) := {x : A | ∀ k ∈ Finset.range (n + 1), h ^ k * x ∈ U n}
  have hv (n : ℕ) : V n ∈ 𝓝 (0 : A) := by
    apply (Finset.range (n + 1)).eventually_all.mpr
    intro k _
    have hc := (continuous_const (y := h ^ k)).mul continuous_id
    exact hc.continuousAt (x := 0) (show U n ∈ 𝓝 (h ^ k * (0 : A)) by
      rw [mul_zero]; exact hU.mem n)
  choose a ha w hw using fun n y ↦ happrox n (V n) (hv n) y
  let y : ℕ → B := Nat.rec b w
  let z (n : ℕ) := a n (y n)
  have he (n : ℕ) : j h * y n = f (z n) + j h ^ 2 * y (n + 1) := hw _ _
  let F (n k : ℕ) : Fin r → A := (h ^ n) • z (n + k)
  have hs (k : ℕ) : Summable (fun n ↦ F n k) := by
    rw [Pi.summable]
    intro i
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      Nat.cofinite_eq_atTop]
    apply hU.tendsto
    intro n
    exact hU.antitone (Nat.le_add_right n k)
      (ha _ (y (n + k)) i n (Finset.mem_range.mpr (by omega)))
  let T (k : ℕ) := ∑' n, F n k
  have ht (k : ℕ) : T k = z k + h • T (k + 1) := by
    have hsum : HasSum (fun n ↦ F (n + 1) k) (h • T (k + 1)) := by
      convert (hs (k + 1)).hasSum.const_smul h using 1
      ext n i
      simp [F, pow_succ', mul_assoc, Nat.add_assoc, Nat.add_comm 1 k]
    have ht' := (hs k).sum_add_tsum_nat_add 1
    rw [hsum.tsum_eq, Finset.sum_range_one] at ht'
    simpa [F] using ht'.symm
  let e (k : ℕ) := f (T k) - j h * y k
  have Herr (k : ℕ) : e k = j h * e (k + 1) := by
    unfold e
    rw [ht, map_add, map_smul, Algebra.smul_def]
    linear_combination -(he k)
  have hiter (k : ℕ) : e 0 = j h ^ k * e k := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, pow_succ, mul_assoc, ← Herr]
  exact ⟨T 0, sub_eq_zero.mp (hsep (e 0) (fun n ↦ ⟨e n, hiter n⟩))⟩

end

/-- A finite special fibre lifts to algebraic finiteness. There is no
continuity or completeness hypothesis on the target B. -/
theorem finite_of_arc (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (m : Ideal A) [m.IsMaximal] (h : A) (hh : h ∈ m)
    (N : ℕ) (hN : 0 < N) (hm : ∀ a ∈ m ^ N, j h ^ 2 ∣ j a)
    (hfin : Module.Finite A (B ⧸ Ideal.span {j h}))
    (hsep : ∀ x : B, (∀ n : ℕ, j h ^ n ∣ x) → x = 0) : Module.Finite A B := by
  let I := Ideal.span {j h}
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := B ⧸ I)
  let q := Ideal.Quotient.mkₐ A I
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (g i)
  let f := Fintype.linearCombination A z
  have hrep (b : B) : ∃ c w, b = f c + j h * w := by
    have hb : q b ∈ Submodule.span A (Set.range g) := by rw [hg]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hb
    have he : q (f c) = q b := by
      change q (∑ i, c i • z i) = _
      simp only [map_sum, map_smul, show ∀ i, q (z i) = g i from hz]
      exact hc
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
      (show b - f c ∈ I from Ideal.Quotient.eq.mp he.symm)
    exact ⟨c, w, by rw [← hw, add_sub_cancel]⟩
  have happ (_n : ℕ) (U : Set A) (hU : U ∈ 𝓝 (0 : A)) (b : B) :
      ∃ c : Fin r → A, (∀ i, c i ∈ U) ∧ ∃ w : B, j h * b = f c + j h ^ 2 * w := by
    obtain ⟨c, w, hw⟩ := hrep b
    have hcl (i : Fin r) : -(h * c i) ∈ closure ((m ^ N : Ideal A) : Set A) := by
      rw [Double.closure_power p m (isClosed_of_isMaximal m)
        (Ideal.IsPrime.isRadical inferInstance) hN]
      exact m.neg_mem (m.mul_mem_right _ hh)
    choose a ha ha' using fun i ↦ (mem_closure_iff_nhds_zero.mp (hcl i)) U hU
    choose d hd using fun i ↦ hm _ (ha i)
    refine ⟨a + h • c, fun i ↦ ?_, w - ∑ i, d i * z i, ?_⟩
    · change a i + h * c i ∈ U
      simpa only [sub_neg_eq_add] using ha' i
    have he : f a = j h ^ 2 * ∑ i, d i * z i := by
      change (∑ i, a i • z i) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by rw [Algebra.smul_def, hd, mul_assoc])
    rw [hw, map_add, map_smul, he, Algebra.smul_def]
    ring
  apply Module.Finite.of_surjective f
  intro b
  obtain ⟨c, w, hw⟩ := hrep b
  obtain ⟨d, hd⟩ := arc_sum f h happ hsep w
  exact ⟨c + d, by rw [map_add, hd, ← hw]⟩

end ScottishTwenty.Ordinary
end
