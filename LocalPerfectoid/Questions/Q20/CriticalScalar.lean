module
public import LocalPerfectoid.Questions.Q20.CriticalPower
public import LocalPerfectoid.Questions.Q20.Geometric

/-! # Nonconstant coefficients at a tame fibre -/

@[expose] public section
namespace ScottishTwenty.Critical
open Polynomial
variable {S : Type} [CommRing S]

lemma constant_poly {K : Type} [Field K] [IsAlgClosed K] {P F : K[X]}
    (hs : F.Separable) (hd : P.natDegree < F.natDegree)
    (h : ∀ y z : K, F.eval y = 0 → F.eval z = 0 → P.eval y = P.eval z) :
    P = C (P.coeff 0) := by
  classical
  let R := F.roots.toFinset
  have hc : Fintype.card R = F.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits F).natDegree_eq_card_roots]
  have hi (z : R) : F.eval (z : K) = 0 := (mem_roots (show F ≠ 0 from
    fun hz ↦ by rw [hz, natDegree_zero] at hd; omega)).mp (Multiset.mem_toFinset.mp z.property)
  have : Nonempty R := Fintype.card_pos_iff.mp (by rw [hc]; exact (Nat.zero_le _).trans_lt hd)
  let y := Classical.choice this
  have he : P = C (P.eval (y : K)) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective (p := (· ∈ R)))
    · intro z
      rw [eval_sub, eval_C, h _ _ (hi z) (hi y), sub_self]
    · rw [hc]
      apply (natDegree_sub_le _ _).trans_lt
      rw [natDegree_C]
      exact max_lt hd ((Nat.zero_le _).trans_lt hd)
  rw [he, coeff_C_zero]

lemma rem_eval {F P : S[X]} {K : Type} [CommRing K] [Algebra S K] {y : K}
    (hy : aeval y F = 0) : aeval y (P %ₘ F) = aeval y P := by
  simpa only [map_add, map_mul, hy, zero_mul, add_zero] using
    congrArg (aeval y) (modByMonic_add_div P F)

def vanishes (I : Ideal S) (P : S[X]) : Prop :=
  ∀ i : ℕ, i ≠ 0 → P.coeff i ∈ I

lemma vanishes.of_constancy {A : Type} [CommRing A] [Algebra S A] {F P : S[X]}
    (hm : F.Monic)
    (hd : 0 < F.natDegree) (hs : F.Separable) (I : Ideal A) (hI : I.IsRadical)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra S K] [Algebra A K] [IsScalarTower S A K],
      (∀ a ∈ I, algebraMap A K a = 0) →
      ∀ y z : K, aeval y F = 0 → aeval z F = 0 → aeval y P = aeval z P) :
    vanishes (I.comap (algebraMap S A)) (P %ₘ F) := by
  intro i hi
  rw [Ideal.mem_comap]
  apply hI
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro q ⟨hq, hqp⟩
  let K := AlgebraicClosure q.ResidueField
  let g := algebraMap q.ResidueField K
  let f := g.comp (algebraMap A q.ResidueField)
  have : IsScalarTower S A K := inferInstance
  have hf (a) : f a = 0 ↔ a ∈ q := by
    rw [← Ideal.algebraMap_residueField_eq_zero]
    exact map_eq_zero_iff _ g.injective
  apply (hf _).mp
  have ht : (P %ₘ F).natDegree < F.natDegree := natDegree_modByMonic_lt P hm
    (by intro hF; rw [hF, natDegree_one] at hd; omega)
  have hu : ((P %ₘ F).map (algebraMap S K)).natDegree < (F.map (algebraMap S K)).natDegree := by
    rw [hm.natDegree_map]
    exact natDegree_map_le.trans_lt ht
  have he : (P %ₘ F).map (algebraMap S K) = C (((P %ₘ F).map (algebraMap S K)).coeff 0) := by
    apply constant_poly hs.map hu
    intro y z hy hz
    rw [eval_map, ← aeval_def] at hy hz
    rw [eval_map, eval_map, ← aeval_def, ← aeval_def, rem_eval hy, rem_eval hz]
    exact h K (fun a ha ↦ (hf _).mpr (hq ha)) y z hy hz
  change algebraMap S K _ = 0
  rw [← coeff_map, he, coeff_C_of_ne_zero hi]

end ScottishTwenty.Critical
end
