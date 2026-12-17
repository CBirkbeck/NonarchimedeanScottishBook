module
public import LocalPerfectoid.Questions.Q20.SwanGeneral
public import LocalPerfectoid.Questions.Q20.StatementSplitting

/-! # A finite equivariant root family on a perfectoid splitting cover

The uniform completion theorem supplies a perfectoid extension with a
finite group whose fixed ring is the base. Enlarging the splitting list
by all its translates gives a finite equivariant family, even for
inseparable equations or when the base has zero divisors.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A]

/-- The splitting only has to hold for a subfamily. The enlarged family
is closed under the group and every one of its entries is a root. -/
theorem equivariant_roots {P : Type} [CommRing P] [Algebra A P]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G P] [SMulCommClass G A P]
    (F : A[X]) (hn : 0 < F.natDegree) (x : Fin F.natDegree → P)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i))) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ) (_ : MulAction G Λ) (t : Λ → P),
      (∀ (g : G) i, g • t i = t (g • i)) ∧ (∀ i, aeval (t i) F = 0) ∧
      ∃ j : Fin F.natDegree → Λ, F.map (algebraMap A P) = ∏ i, (X - C (t (j i))) := by
  have : Nonempty (Fin F.natDegree) := Fin.pos_iff_nonempty.mp hn
  have hroot (i : Fin F.natDegree) : aeval (x i) F = 0 := by
    rw [aeval_def,← eval_map,hx,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let Λ := G × Fin F.natDegree
  let act : MulAction G Λ :=
    { smul g u := (g * u.1, u.2)
      one_smul u := Prod.ext (one_mul u.1) rfl
      mul_smul g h u := Prod.ext (mul_assoc g h u.1) rfl }
  let t (u : Λ) := u.1 • x u.2
  refine ⟨Λ,inferInstance,inferInstance,act,t,fun g u ↦ (mul_smul g u.1 (x u.2)).symm,
    fun u ↦ ?_,fun i ↦ (1,i),?_⟩
  · change aeval ((MulSemiringAction.toAlgHom A P u.1) (x u.2)) F = 0
    rw [aeval_algHom_apply,hroot,map_zero]
  simpa only [t,one_smul] using hx

variable (p : ℕ) [Fact p.Prime] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A]

/-- A perfectoid invariant extension with a chosen equivariant family of
roots including a complete splitting of F. No module-finiteness of P over
A is asserted. -/
theorem perfectoid_roots (F : A[X]) (hF : F.Monic) (hn : 0 < F.natDegree) :
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P)
      (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G)
      (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ) (_ : MulAction G Λ) (t : Λ → P),
      Injective (algebraMap A P) ∧ (∀ (g : G) i, g • t i = t (g • i)) ∧
      (∀ i, aeval (t i) F = 0) ∧
      ∃ j : Fin F.natDegree → Λ, F.map (algebraMap A P) = ∏ i, (X - C (t (j i))) := by
  have : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
  obtain ⟨w,hw⟩ := exists_parameter A
  let G := Equiv.Perm (Fin F.natDegree)
  obtain ⟨P,cr,us,ag,tr,ta,co,sep,per,al,ac,sct,sm,inv,he,x,hx⟩ :=
    (swan_finite p A (AdjoinRoot F) w hw).splitting hF
  obtain ⟨Λ,ft,ne,act,t,ht⟩ := equivariant_roots G F hn x hx
  exact ⟨P,cr,us,ag,tr,ta,co,sep,per,al,G,inferInstance,inferInstance,ac,sct,sm,inv,
    Λ,ft,ne,act,t,he.injective,ht⟩

end ScottishTwenty.Ordinary
end
