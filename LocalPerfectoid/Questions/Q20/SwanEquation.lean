module
public import LocalPerfectoid.Questions.Q20.GroupReduction
public import LocalPerfectoid.Questions.Q20.Mono
public import Mathlib.RingTheory.AdjoinRoot

/-! # Descent to Swan quotients of seminormalized monic equations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent Topology

variable {p : ℕ} [hp : Fact p.Prime] {A B S P ι : Type} [CommRing A] [CommRing B]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B] [CommRing S] [Algebra A S]
    [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Algebra A P] (G : Type) [Group G] [Fintype G] [MulSemiringAction G P]
    [ContinuousConstSMul G P] [SMulCommClass G A P] [Algebra.IsInvariant A P G]
    (h : IsEmbedding (algebraMap A P)) [Fintype ι]

include G h in
/-- A splitting cover suffices for every Swan quotient after seminormalization,
even if the quotient is not itself monogenic. -/
theorem perfectoid_quotient (hs : SwanSeminormal B)
    {F : A[X]} {u : AdjoinRoot F →ₐ[A] S} (hu : SwanMap u.toRingHom)
    (σ : S →ₐ[A] B) (hσ : Surjective σ) (x : ι → P)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i)))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  have := Algebra.IsInvariant.isIntegral A P G
  have := reduced_of_swan hs
  let j := σ.comp u
  let b := j (AdjoinRoot.root F)
  have hb : aeval b F = 0 := AdjoinRoot.aeval_algHom_eq_zero F j
  obtain ⟨R, _, _, _, _, hi, e, he, he'⟩ := evaluation b x F hb hx h.injective
  have hz (i : ι) : aeval (x i) F = 0 := by
    rw [aeval_def, ← eval_map, hx, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let g (i : ι) := AdjoinRoot.liftAlgHom F (Algebra.ofId A P) (x i) (hz i)
  choose v hv using fun i ↦ hu.algebra_lift (Laurent.perfectoid_swan (p := p)) (g i)
  let m := AlgHom.pi v
  let l := e.comp m.toRingHom
  let r := (algebraMap B R).comp σ.toRingHom
  have hagree : l.comp (algebraMap A S) = r.comp (algebraMap A S) := by
    ext a
    change e (m (algebraMap A S a)) = algebraMap B R (σ (algebraMap A S a))
    rw [m.commutes, σ.commutes]
    exact he a
  have hroot : m (u (AdjoinRoot.root F)) = x := by
    funext i
    change v i _ = _
    rw [hv]
    exact AdjoinRoot.liftAlgHom_root F _ _ _
  have hl : l = r := by
    apply hu.unique
    intro c
    induction c using AdjoinRoot.induction_on with
    | ih z =>
      change l (u (AdjoinRoot.mk F z)) = r (u (AdjoinRoot.mk F z))
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_def, hom_eval₂, hom_eval₂, hagree]
      have heq : l (u (AdjoinRoot.root F)) = r (u (AdjoinRoot.root F)) := by
        change e (m (u _)) = _
        rw [hroot]
        exact he'
      rw [heq]
  obtain ⟨v⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  apply perfectoid_of_scaled v _ w hw
  intro c
  obtain ⟨y, hy⟩ := hσ c.val
  apply scaled_of_evaluation G h v c hs (m y) hi e he
  exact (DFunLike.congr_fun hl y).trans (congrArg (algebraMap B R) hy)

variable {F : A[X]} (hF : F.Monic) {w : powerBoundedSubring A}
    {hw : IsPseudoUniformizer (w : A)}
    (hG : groupCase p w hw (Equiv.Perm (Fin F.natDegree)))

include hF hG in
theorem split_target :
    let G := Equiv.Perm (Fin F.natDegree)
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
      IsEmbedding (algebraMap A P) ∧
      ∃ x : Fin F.natDegree → P, F.map (algebraMap A P) = ∏ i : Fin F.natDegree,
      ((X : P[X]) - C (x i)) := by
  intro G
  obtain ⟨D, _, _, _, _, _, _, x, hi, hD, hx, _⟩ :=
    symmetric (Laurent.perfectoid_swan (p := p)) (perfect_residue p) hF
  obtain ⟨Q, c, u, t, t', tt, cp, sep, pf, a, m, k, l, i, he, ⟨ρ⟩⟩ := cover G hi (hG D hi hD)
  have hρ := map_factor ρ.toRingHom hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A D) = algebraMap A Q from
    RingHom.ext ρ.commutes] at hρ
  exact ⟨Q, c, u, t, t', tt, cp, sep, pf, a, m, k, l, i, he, _, hρ⟩

include hF hG in
theorem monogenic (hs : SwanSeminormal B) (b : B) (hg : Surjective (aeval (R := A) b))
    (hb : aeval b F = 0) : PerfectoidCompletion B w p hw := by
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, _, _, _, he, x, hx⟩ := split_target hF hG
  exact perfectoid_monogenic (Equiv.Perm (Fin F.natDegree)) he hs b hg F hb x hx w hw

include hF hG in
theorem swan_quotient (hs : SwanSeminormal B) {u : AdjoinRoot F →ₐ[A] S}
    (hu : SwanMap u.toRingHom) (σ : S →ₐ[A] B) (hσ : Surjective σ) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, _, _, _, he, x, hx⟩ := split_target hF hG
  exact perfectoid_quotient (Equiv.Perm (Fin F.natDegree)) he hs hu σ hσ x hx w hw

end ScottishTwenty.Ordered
end
