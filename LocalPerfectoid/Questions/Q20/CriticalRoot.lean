module
public import LocalPerfectoid.Questions.Q20.CriticalCorrection
public import LocalPerfectoid.Questions.Q20.ProjectiveRoots

/-! # Root approximation preserving all geometric collisions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

open TauCeti.Perfectoid
namespace Data
variable {A : Type} [CommRing A] [Algebra S A] (D : Data S ι)
local notation "j" => algebraMap S D.Model

theorem all_at {u : D.Model} (h : ∀ i, D.At A i u) (K : Type) [Field K] [IsAlgClosed K]
    [Algebra S K] [Algebra A K] [IsScalarTower S A K] (g k : D.Model →ₐ[S] K)
    (he : g D.x = k D.x) : g u = k u := by
  by_cases hcrit : ∃ i, g D.x = algebraMap S K (D.a i)
  · obtain ⟨i, hi⟩ := hcrit
    exact h i K g k hi (he.symm.trans hi)
  have he' : g = k := by
    apply D.ext he
    intro i
    apply mul_left_cancel₀ (show D.b (g D.x) i ≠ 0 from
      sub_ne_zero.mpr (fun hh ↦ hcrit ⟨i, hh⟩))
    have hg := sub_eq_zero.mp ((D.solution_hom g).2.1 i)
    have hk := sub_eq_zero.mp ((D.solution_hom k).2.1 i)
    rw [← he] at hk
    exact hg.trans hk.symm
  rw [he']

theorem simultaneous_at (w : S) (Q : ι → S[X]) (u : D.Model)
    (h : ∀ i, D.At A i (u - j w * aeval (D.y i) (Q i))) :
    ∀ i, D.At A i (u - j w * (∑ i, aeval (D.y i) (Q i))) := by
  classical
  intro i K _ _ _ _ _ g k hg hk
  let f l := aeval (D.y l) (Q l)
  have hs : g (∑ l ∈ Finset.univ.erase i, f l) = k (∑ l ∈ Finset.univ.erase i, f l) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hil := ((Finset.mem_erase.mp hl).1).symm
    unfold f
    rw [← aeval_algHom_apply, ← aeval_algHom_apply,
      D.other i l hil g hg, D.other i l hil k hk]
  have he := h i K g k hg hk
  change g (u - j w * (∑ l, f l)) = k (u - j w * (∑ l, f l))
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), mul_add, ← sub_sub,
    map_sub g, map_sub k, map_mul g, map_mul k, hs, AlgHom.commutes, AlgHom.commutes, he]

variable {p : ℕ} [hp : Fact p.Prime] [Nontrivial S] [IsIntegralPerfectoid p S]

lemma root {v : S} (hv : v ^ (p * p) ∣ (p : S)) (ha : Adjust p A v)
    (x : D.Model) (hx : ∀ i, D.At A i x) :
    ∃ y : D.Model, (∀ i, D.At A i y) ∧ j (v ^ p) ∣ x - y ^ p := by
  obtain ⟨u, hu⟩ := Content.lattice_roots (S := S) (p := p) x
  have hd := _root_.map_dvd (j) hv
  rw [map_natCast] at hd
  obtain ⟨z, hz⟩ := hd.trans (dvd_neg.mpr hu)
  have he : x = u ^ p - j (v ^ (p * p)) * z := by rw [← hz]; ring
  choose Q hQ using fun i ↦ D.correction hv ha i u z (by rw [← he]; exact hx i)
  let y := u - j (v ^ p) * ∑ i, aeval (D.y i) (Q i)
  refine ⟨y, D.simultaneous_at _ Q _ hQ, ?_⟩
  have hd' : j (v ^ p) ∣ (p : D.Model) :=
    (_root_.map_dvd (j) (pow_dvd_pow _ (Nat.le_mul_of_pos_right p hp.out.pos))).trans hd
  have hu' : j (v ^ p) ∣ u - y := by unfold y; rw [sub_sub_cancel]; exact dvd_mul_right _ _
  simpa only [sub_add_sub_cancel] using dvd_add (hd'.trans hu)
    (hu'.trans (sub_dvd_pow_sub_pow u y p))

end Data
end ScottishTwenty.Critical
end
