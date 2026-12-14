module

public import LocalPerfectoid.Questions.Q26.TwentySixSheafPresentation
public import LocalPerfectoid.Questions.Q26.TwentySixCoh

/-!
# Problem 26. Vanishing for quasi-coherent modules

Local presentations suffice to prove that the underlying abelian sheaf
is flasque when the structure sheaf of an irreducible space has invertible
restriction maps to every nonempty open. This yields positive-degree
cohomology vanishing for all quasi-coherent modules, in particular for
all locally finitely presented modules.
-/

@[expose] public section

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite

namespace ScottishTwentySix

universe u

variable {X : TopCat.{u}} [IrreducibleSpace X]
  (O : TopCat.Sheaf CommRingCat.{u} X)
  (hO : ∀ (U V : Opens X) (i : U ⟶ V), Nonempty U → IsIso (O.obj.map i.op))
  (M : SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat)).obj O))

include hO

theorem quasicoherent_restrictions [M.IsQuasicoherent] :
    LocalRestrictionIsos ((SheafOfModules.toSheaf _).obj M) := by
  obtain ⟨q⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := M)
  intro x
  obtain ⟨T,i,hi,hx⟩ := (Opens.mem_grothendieckTopology X).mp
    (q.coversTop ⊤) x trivial
  obtain ⟨j,⟨g⟩⟩ := (Sieve.mem_ofObjects_iff q.X i).mp hi
  refine ⟨q.X j, g.le hx, ?_⟩
  intro U V f hV hU
  let U' : Over (q.X j) := Over.mk (homOfLE (f.le.trans hV))
  let V' : Over (q.X j) := Over.mk (homOfLE hV)
  let f' : U' ⟶ V' := Over.homMk f
  refine presentation_restrictions _ ?_ (q.presentation j) U' V' f' hU
  intro A B k hA
  have := hO A.left B.left k.left hA
  exact (forget₂ CommRingCat RingCat).map_isIso (O.obj.map k.left.op)

theorem quasicoherent_acyclic [M.IsQuasicoherent] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf _).obj M) (n+1)) :=
  acyclic_local _ (quasicoherent_restrictions O hO M) n

theorem quasicoherent_acyclic_open [M.IsQuasicoherent] (n : ℕ) (U : Opens X) :
    Subsingleton (CategoryTheory.Sheaf.H'.{u} ((SheafOfModules.toSheaf _).obj M) (n+1) U) :=
  acyclic_open_local _ (quasicoherent_restrictions O hO M) n U

theorem finitePresentation_acyclic [M.IsFinitePresentation] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf _).obj M) (n+1)) :=
  quasicoherent_acyclic O hO M n

end ScottishTwentySix
