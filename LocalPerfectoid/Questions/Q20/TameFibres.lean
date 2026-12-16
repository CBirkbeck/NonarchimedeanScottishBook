module
public import LocalPerfectoid.Questions.Q20.CharacterSplit
public import LocalPerfectoid.Questions.Q20.SumAny

/-! # Seminormalizations of quotients of arbitrary tame radical equations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p m : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

theorem perfectoid_subintegral_tame_any (hs : SwanSeminormal B)
    (hm : 0 < m) (hc : m.Coprime p)
    {a : A} {j : AdjoinRoot (X^m-C a) →ₐ[A] B} (h : Subintegral j.toRingHom)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    have : Subsingleton B := Module.subsingleton A B
    apply Tame.perfectoid_sum_any hs hm hc _ w hw
    intro b
    exact ⟨0,fun _ ↦ 0,Subtype.ext (Subsingleton.elim _ _),fun i ↦ Fin.elim0 i⟩
  | inr hA =>
    have : IsReduced A := reduced_of_swan (Laurent.perfectoid_swan (p := p))
    have hi : Injective (algebraMap A (AdjoinRoot (X^m-C a))) := by
      apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C a hm.ne')
      rw [degree_X_pow_sub_C hm]
      exact_mod_cast hm
    have hi' : Injective (algebraMap A B) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨n,hn⟩ := h.support (algebraMap A _ x) ((j.commutes x).trans hx)
      apply IsReduced.eq_zero
      exact ⟨n,hi (by rw [map_pow,hn,map_zero])⟩
    apply Tame.perfectoid_sum_any hs hm hc _ w hw
    intro b
    exact ⟨m,Tame.radical_sum_any hs hi' hm hc h.swanMap b⟩

theorem perfectoid_subintegral_tame (_hu : IsUnit (p:A)) (hs : SwanSeminormal B)
    (hm : 0 < m) (hc : m.Coprime p)
    {a : A} {j : AdjoinRoot (X^m-C a) →ₐ[A] B} (h : Subintegral j.toRingHom)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  exact perfectoid_subintegral_tame_any hs hm hc h w hw

namespace SwanObject

theorem perfectoid_tame_any (hm : 0 < m) (hc : m.Coprime p) (a : A)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    let R := AdjoinRoot (X^m-C a)
    let S := ring R
    let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
    let : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Module.Finite A R := (monic_X_pow_sub_C a hm.ne').finite_adjoinRoot
    let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
    PerfectoidCompletion S w p hw := by
  intro R S alg tower fin inte
  exact perfectoid_subintegral_tame_any (B := ↥S) (swan R) hm hc (j := IsScalarTower.toAlgHom A R S)
    (subintegral R) w hw

theorem perfectoid_tame (_hu : IsUnit (p:A)) (hm : 0 < m) (hc : m.Coprime p) (a : A)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    let R := AdjoinRoot (X^m-C a)
    let S := ring R
    let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
    let : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Module.Finite A R := (monic_X_pow_sub_C a hm.ne').finite_adjoinRoot
    let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
    PerfectoidCompletion S w p hw := by
  exact perfectoid_tame_any hm hc a w hw

end SwanObject

/-- The hypothesis on fibres is relative to the actual subalgebra generated
by the given element. The radical equation may have arbitrary additional relations. -/
theorem perfectoid_tame_fibres_any (hs : SwanSeminormal B)
    (hm : 0 < m) (hc : m.Coprime p) (b : B) {a : A} (hb : b^m = algebraMap A B a)
    (hf : ∀ (q : Ideal (Algebra.adjoin A ({b} : Set B))) [q.IsPrime] (x : B),
      Descent.ScalarFibre q x)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  let R := AdjoinRoot (X^m-C a)
  let S := SwanObject.ring R
  let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite A R := (monic_X_pow_sub_C a hm.ne').finite_adjoinRoot
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
  have h : aeval b (X^m-C a) = 0 := by rw [map_sub,map_pow,aeval_X,aeval_C,hb,sub_self]
  let e : R →ₐ[A] B := AdjoinRoot.liftAlgHom (X^m-C a) (Algebra.ofId A B) b h
  exact extend_scalar (R := R) (S := ↥S) (SwanObject.subintegral R) hs b e
    (AdjoinRoot.root (X^m-C a)) (AdjoinRoot.liftAlgHom_root _ _ _ _) hf
    (SwanObject.perfectoid_tame_any hm hc a w hw)

theorem perfectoid_tame_fibres (_hu : IsUnit (p:A)) (hs : SwanSeminormal B)
    (hm : 0 < m) (hc : m.Coprime p) (b : B) {a : A} (hb : b^m = algebraMap A B a)
    (hf : ∀ (q : Ideal (Algebra.adjoin A ({b} : Set B))) [q.IsPrime] (x : B),
      Descent.ScalarFibre q x)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  exact perfectoid_tame_fibres_any hs hm hc b hb hf w hw

theorem perfectoid_prime_fibres (hu : IsUnit (p:A)) (hs : SwanSeminormal B)
    (hm : m.Prime) (b : B) {a : A} (hb : b^m = algebraMap A B a)
    (hf : ∀ (q : Ideal (Algebra.adjoin A ({b} : Set B))) [q.IsPrime] (x : B),
      Descent.ScalarFibre q x)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  by_cases he : m = p
  · subst m
    exact perfectoid_radical_fibres hu hs b hb hf w hw
  exact perfectoid_tame_fibres_any hs hm.pos ((Nat.coprime_primes hm hp.out).mpr he) b hb hf w hw

end ScottishTwenty
end
