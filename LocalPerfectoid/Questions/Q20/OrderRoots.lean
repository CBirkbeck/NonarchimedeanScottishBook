module
public import LocalPerfectoid.Questions.Q20.Evaluation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fintype

/-! # Enumerating all roots with multiplicity over the residue fields -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Polynomial Function

variable {A K : Type} [CommRing A] [Field K] {n : ℕ}

private lemma count_roots [DecidableEq K] (x : Fin n → K) (a : K) :
    (∏ i, (X - C (x i))).roots.count a = Fintype.card {i // x i = a} := by
  rw [roots_prod _ _ (monic_prod_X_sub_C x _).ne_zero]
  simp_rw [roots_X_sub_C]
  rw [Multiset.bind_singleton, Multiset.count_map, Fintype.card_subtype, Finset.card,
    Finset.filter_val]
  simp only [@eq_comm K a]

theorem reorder (x y : Fin n → K)
    (h : (∏ i, (X - C (x i))) = ∏ i, (X - C (y i))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, x i = y (σ i) := by
  classical
  let : DecidableEq K := Classical.typeDecidableEq _
  have he (a : K) : Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
    exact (count_roots x a).symm.trans ((congrArg (fun P : K[X] ↦ P.roots.count a) h).trans
      (count_roots y a))
  let e := fun a ↦ Fintype.equivOfCardEq (he a)
  exact ⟨Equiv.ofFiberEquiv e, fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩

private lemma enumerate (m : Multiset K) :
    ∃ x : Fin m.card → K, (m.map (fun a ↦ X - C a)).prod = ∏ i, (X - C (x i)) := by
  induction m using Multiset.induction_on with
  | empty => rw [Multiset.card_zero]; exact ⟨Fin.elim0, by simp⟩
  | @cons a s ih =>
    obtain ⟨x, hx⟩ := ih
    rw [Multiset.card_cons]
    exact ⟨Fin.cons a x, by simp [Fin.prod_univ_succ, hx]⟩

private lemma split_field [IsAlgClosed K] {F : A[X]} (h : F.Monic) (f : A →+* K) :
    ∃ x : Fin F.natDegree → K, F.map f = ∏ i, (X - C (x i)) := by
  have hs := IsAlgClosed.splits (F.map f)
  obtain ⟨x, hx⟩ := enumerate (F.map f).roots
  have hd := hs.natDegree_eq_card_roots.symm.trans (h.natDegree_map f)
  exact ⟨fun i ↦ x (finCongr hd.symm i), (hs.eq_prod_roots_of_monic (h.map f)).trans
    (hx.trans ((finCongr hd.symm).prod_comp (fun i ↦ X - C (x i))).symm)⟩

theorem split [IsReduced A] {F : A[X]} (h : F.Monic) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D),
      Injective (algebraMap A D) ∧
      ∃ x : Fin F.natDegree → D, F.map (algebraMap A D) = ∏ i, (X - C (x i)) := by
  let L (q : PrimeSpectrum A) := AlgebraicClosure q.asIdeal.ResidueField
  let ψ (q : PrimeSpectrum A) := (algebraMap q.asIdeal.ResidueField (L q)).comp
    (algebraMap A q.asIdeal.ResidueField)
  choose y hy using fun q ↦ split_field h (ψ q)
  let D := ∀ q : PrimeSpectrum A, L q
  let j : A →+* D := RingHom.pi ψ
  let := j.toAlgebra
  have hi : Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_bot_iff.mp
    rw [← show nilradical A = ⊥ from nilradical_eq_zero A, nilradical_eq_sInf]
    intro a ha
    apply Ideal.mem_sInf.mpr
    intro q hq
    have : q.IsPrime := hq
    let t : PrimeSpectrum A := ⟨q, hq⟩
    have hz : ψ t a = 0 := congrFun (RingHom.mem_ker.mp ha) t
    exact Ideal.algebraMap_residueField_eq_zero.mp
      ((algebraMap q.ResidueField (L t)).injective (hz.trans (map_zero _).symm))
  refine ⟨D, inferInstance, j.toAlgebra, hi, fun i q ↦ y q i, ?_⟩
  ext m q
  let r := Pi.evalRingHom L q
  have he : (F.map j).map r = (∏ i, (X - C (fun q ↦ y q i))).map r := by
    rw [Polynomial.map_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact hy q
  have he' := congrArg (fun P : (L q)[X] ↦ P.coeff m) he
  simp only [coeff_map] at he'
  rw [coeff_map]
  exact he'

end ScottishTwenty.Ordered
end
