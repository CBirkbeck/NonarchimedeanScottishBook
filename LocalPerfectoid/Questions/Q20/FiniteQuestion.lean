module
public import LocalPerfectoid.Questions.Q20.ManySplittings
public import LocalPerfectoid.Questions.Q20.CompletedCover

/-! # Testing uniform completion on monogenic algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w:A)}

/-- Uniform completion of the concrete Swan seminormalization. -/
def Statement (p : ℕ) [Fact p.Prime] (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w:A)) (D : Type) [CommRing D] [Algebra A D]
    [Algebra.IsIntegral A D] : Prop :=
  let S := ring D
  let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
  let : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
  PerfectoidCompletion S w p hw

def FiniteCase (p : ℕ) [Fact p.Prime] (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w:A)) : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra A D] [Module.Finite A D], Statement p w hw D

def MonicCase (p : ℕ) [Fact p.Prime] (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w:A)) : Prop :=
  ∀ (F : A[X]) (hF : F.Monic),
    let : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
    Statement p w hw (AdjoinRoot F)

omit [Algebra.IsIntegral A B] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] in
private lemma hit_aux {D S : Type} [CommRing D] [CommRing S] [Algebra A D] [Algebra A S]
    [Algebra.IsIntegral A S] (j : D →ₐ[A] S) (hj : Subintegral j.toRingHom)
    (h : PerfectoidCompletion S w p hw) (hs : SwanSeminormal B) (e : D →ₐ[A] B) (x : D) :
    Image.FromCompletion w hw p (e x) := by
  obtain ⟨g,hg⟩ := Subintegral.algebra_lift (e := j) hj hs e
  exact ⟨S,_,_,_,g,h,j x,hg x⟩

omit [Algebra.IsIntegral A B] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] in
set_option maxHeartbeats 1200000 in
theorem Statement.hit {D : Type} [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (h : Statement p w hw D) (hs : SwanSeminormal B) (e : D →ₐ[A] B) (x : D) :
    Image.FromCompletion w hw p (e x) := by
  let S := ring D
  let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
  exact hit_aux (S := ↥S) (IsScalarTower.toAlgHom A D S) (subintegral D) h hs e x

theorem sufficient (h : MonicCase p w hw) (hs : SwanSeminormal B) :
    PerfectoidCompletion B w p hw := by
  apply Image.generated w hw Set.univ
  · intro b _
    obtain ⟨F,hF,hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    have : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
    let e := AdjoinRoot.liftAlgHom F (Algebra.ofId A B) b hb
    have he : e (AdjoinRoot.root F) = b := AdjoinRoot.liftAlgHom_root _ _ _ _
    exact he ▸ Statement.hit (h F hF) hs e (AdjoinRoot.root F)
  · intro q hq b
    let c : Algebra.adjoin A (Set.univ : Set B) := ⟨b,Algebra.subset_adjoin trivial⟩
    refine ⟨1,c,hq.one_notMem,?_⟩
    rw [map_one,one_mul,show algebraMap _ B c = b from rfl,sub_self]
    exact Ideal.zero_mem _

theorem finite_iff_monic : FiniteCase p w hw ↔ MonicCase p w hw := by
  constructor
  · intro h F hF
    have : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
    exact h _
  intro h D _ _ _
  unfold Statement
  intro S alg tower intS
  exact sufficient h (swan D)

theorem finite_iff_symmetric :
    FiniteCase p w hw ↔ ∀ n : ℕ, Ordered.groupCase p w hw (Equiv.Perm (Fin n)) := by
  rw [finite_iff_monic,← Ordered.symmetric_iff]
  constructor
  · intro h D _ _ _ hs
    exact sufficient h hs
  intro h F hF fin
  unfold Statement
  intro S alg tower intS
  exact h _ (swan _)

end ScottishTwenty.SwanObject
end
