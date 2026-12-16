module
public import LocalPerfectoid.Questions.Q20.CompletedCover
public import LocalPerfectoid.Questions.Q20.GroupCover

/-! # Wild finite-group invariants for uniform completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open scoped nonZeroDivisors
variable {A B G : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G] {w : powerBoundedSubring A}

section Topology
variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    (hw : IsPseudoUniformizer (w : A))
    (hb : (𝓝 (0:B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))

set_option maxHeartbeats 1200000

include hb hw in
/-- The algebraic action remains invariant after uniform completion.
The completion need not be perfectoid. The scalar ring need only
be uniform and Swan-seminormal with perfect residue fields. -/
theorem completed_swan [IsUniform A] (hi : Injective (algebraMap A B))
    (hs : SwanSeminormal A) (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField) :
    ∃ (_ : Algebra A (Completion B)) (_ : MulSemiringAction G (Completion B))
      (_ : ActionCont G (Completion B)) (_ : ActionComm G A (Completion B))
      (_ : Algebra.IsInvariant A (Completion B) G),
      IsEmbedding (algebraMap A (Completion B)) ∧
      (∀ a, algebraMap A (Completion B) a = ↑(algebraMap A B a)) ∧
      (∀ (g : G) (x : B), MulSemiringAction.toRingHom G (Completion B) g (x : Completion B) =
        ↑(g • x)) := by
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  let := localize B w hw
  let : IsTateRing B := isTateRing_of_hasBasis hb
  have : IsUniform B := uniform hb
  have : IsReduced (Completion B) := IsUniform.isReduced
  let i : B →+* Completion B := Completion.coeRingHom
  let f := i.comp (algebraMap A B)
  let := f.toAlgebra
  have hclosed : IsClosedEmbedding (algebraMap A (Completion B)) := Envelope.closed hw hb hi
  let k (s : G) := i.comp (MulSemiringAction.toRingHom G B s)
  have hk (s : G) : Continuous (k s) :=
    (Completion.continuous_coe B).comp (Envelope.cont hb (MulSemiringAction.toAlgHom A B s))
  let v (s : G) := Completion.extensionHom (k s) (hk s)
  have hv (s : G) : Continuous (v s) := Completion.continuous_extension
  have he (s : G) (x : B) : v s (i x) = i (s • x) := Completion.extensionHom_coe _ _ _
  obtain ⟨act,hcont,hsm,hInv,he'⟩ := Ordered.complete_action (A := A) G i
    Completion.denseRange_coe (fun _ ↦ rfl) v hv he hs hf hclosed
  exact ⟨f.toAlgebra,act,hcont,hsm,hInv,hclosed.isEmbedding,fun _ ↦ rfl,he'⟩

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

include hb hw hp in
theorem completed_any (hi : Injective (algebraMap A B)) :
    ∃ (_ : Algebra A (Completion B)) (_ : MulSemiringAction G (Completion B))
      (_ : ActionCont G (Completion B)) (_ : ActionComm G A (Completion B))
      (_ : Algebra.IsInvariant A (Completion B) G),
      IsEmbedding (algebraMap A (Completion B)) ∧
      (∀ a, algebraMap A (Completion B) a = ↑(algebraMap A B a)) ∧
      (∀ (g : G) (x : B), MulSemiringAction.toRingHom G (Completion B) g (x : Completion B) =
        ↑(g • x)) := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  exact completed_swan hw hb hi (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p)

end Topology

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A] [Algebra.IsIntegral A B]

theorem cover_any (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B))
    (hw : IsPseudoUniformizer (w:A)) (hP : PerfectoidCompletion B w p hw) :
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
      IsEmbedding (algebraMap A P) ∧ Nonempty (B →ₐ[A] P) :=
  Ordered.cover G hi hP

end ScottishTwenty.Solvable
end
