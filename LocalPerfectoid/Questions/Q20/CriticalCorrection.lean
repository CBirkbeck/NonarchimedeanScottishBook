module
public import LocalPerfectoid.Questions.Q20.CriticalBranch
public import LocalPerfectoid.Questions.Q20.CriticalAdjust

/-! # Correcting collisions of approximate roots branch by branch -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

namespace Data
variable {A : Type} [CommRing A] [Algebra S A] (D : Data S ι)

def At (A : Type) [CommRing A] [Algebra S A] (i : ι) (u : D.Model) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra S K] [Algebra A K]
    [IsScalarTower S A K] (g k : D.Model →ₐ[S] K),
    g D.x = algebraMap S K (D.a i) → k D.x = algebraMap S K (D.a i) →
    g u = k u

def cutIdeal (A : Type) [CommRing A] [Algebra S A] (i : ι) : Ideal A :=
  (Ideal.span {algebraMap S A (D.t i)}).radical

lemma cutIdeal_rad (i) : (D.cutIdeal A i).IsRadical := Ideal.radical_isRadical _

lemma zero_at {K : Type} [Field K] [Algebra S K] [Algebra A K] [IsScalarTower S A K]
    (g : D.Model →ₐ[S] K) (i : ι) (h : g D.x = algebraMap S K (D.a i)) :
    ∀ s ∈ D.cutIdeal A i, algebraMap A K s = 0 := by
  have he := sub_eq_zero.mp ((D.solution_hom g).2.1 i)
  rw [h, b, sub_self, zero_mul] at he
  rintro s ⟨n, hn⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hn
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow, hc, map_mul, ← IsScalarTower.algebraMap_apply, ← he, zero_mul]

lemma at_of_vanishes {i : ι} {P : S[X]} {u : D.Model} (hu : D.Projects u i P)
    (h : vanishes ((D.cutIdeal A i).comap (algebraMap S A)) P) : D.At A i u := by
  intro K _ _ _ _ _ g k hg hk
  have he : P.map (algebraMap S K) = C (algebraMap S K (P.coeff 0)) := by
    ext j
    rw [coeff_map]
    by_cases hj : j = 0
    · rw [hj, coeff_C_zero]
    rw [coeff_C_of_ne_zero hj, IsScalarTower.algebraMap_apply S A K]
    exact D.zero_at (A := A) g i hg _ (h _ hj)
  rw [hu K g hg, hu K k hk, ← eval_map_algebraMap, ← eval_map_algebraMap, he, eval_C, eval_C]

variable {p : ℕ} [hp : Fact p.Prime] [Nontrivial S]
local notation "j" => algebraMap S (D.Model)

lemma coeff_mem {v : S} (hv : v ^ (p * p) ∣ (p : S)) (i : ι) (u z : D.Model)
    (h : D.At A i (u ^ p - j (v ^ (p * p)) * z))
    {P : S[X]} (hd : P.natDegree < (D.fibre i).natDegree) (hP : D.Projects u i P) :
    ∀ k : ℕ, k ≠ 0 → (P.coeff k) ^ p ∈
      (D.cutIdeal A i).comap (algebraMap S A) ⊔ Ideal.span {v ^ (p * p)} := by
  obtain ⟨Q, hQ⟩ := D.represents z i
  apply order (D.fibre_monic i) (D.fibre_sep i) hd _ hv (Q := Q)
  apply vanishes.of_constancy (D.fibre_monic i) (D.fibre_deg i) (D.fibre_sep i)
    _ (D.cutIdeal_rad _)
  intro K _ _ _ _ _ hK y w hy hw
  have ht : algebraMap S K (D.t i) = 0 := by
    rw [IsScalarTower.algebraMap_apply S A K]
    exact hK _ (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  obtain ⟨g, hg, hg'⟩ := D.lift_at i ht y hy
  obtain ⟨k, hk, hk'⟩ := D.lift_at i ht w hw
  have he := h K g k hg hk
  simp only [map_sub, map_pow, map_mul, AlgHom.commutes,
    hP K g hg, hP K k hk, hQ K g hg, hQ K k hk, hg', hk'] at he
  simp only [map_sub, map_pow, map_mul, aeval_C]
  exact he

lemma correction {v : S} (hv : v ^ (p * p) ∣ (p : S)) (ha : Adjust p A v) (i : ι) (u z : D.Model)
    (h : D.At A i (u ^ p - j (v ^ (p * p)) * z)) :
    ∃ Q : S[X], D.At A i (u - j (v ^ p) * aeval (D.y i) Q) := by
  obtain ⟨P, hd, hP⟩ := D.reduced_poly u i
  obtain ⟨Q, hQ⟩ := ha.polynomial _ (D.cutIdeal_rad i) (D.coeff_mem hv i u z h hd hP)
  refine ⟨Q, D.at_of_vanishes ?_ hQ⟩
  intro K _ _ g hg
  rw [map_sub, map_mul, AlgHom.commutes, hP K g hg, ← aeval_algHom_apply, map_sub, map_mul, aeval_C]

end Data
end ScottishTwenty.Critical
end
