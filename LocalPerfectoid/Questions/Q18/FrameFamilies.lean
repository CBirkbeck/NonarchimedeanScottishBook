module
public import LocalPerfectoid.Questions.Q18.CofinalQuotient

/-! # Compatible frames on the small analytic étale site

For a finite étale tower representing the finite frames, taking the
inverse limit on sections commutes with the representing equivalences.
The transition condition on morphisms uses every pair of levels.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] (S : Pair R)
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

/-- A cone of morphisms from a test object into the finite étale tower. -/
def MorphismFamily (U : Etale S) :=
  {a : ∀ n, U ⟶ obj (standard S (B n)) //
    ∀ i j (h : i ≤ j), a j ≫ transition t S i j h = a i}

theorem transition_self (i : ℕ) : transition t S i i le_rfl = 𝟙 _ := by
  unfold transition Site.lift
  rw [seq_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

theorem transition_chain {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    transition t S j k h' ≫ transition t S i j h = transition t S i k (h.trans h') := by
  unfold transition Site.lift
  rw [seq_comp t h h', op_comp, Functor.map_comp, Functor.map_comp]

/-- Successive compatibility implies compatibility with all transitions. -/
theorem family_of_steps {U : Etale S} (a : ∀ n, U ⟶ obj (standard S (B n)))
    (ha : ∀ i, a (i+1) ≫ transition t S i (i+1) (Nat.le_succ i) = a i) :
    ∀ i j (h : i ≤ j), a j ≫ transition t S i j h = a i := by
  intro i j h
  induction h with
  | refl => rw [transition_self, Category.comp_id]
  | @step j h ih =>
    rw [← transition_chain S t h (Nat.le_succ j), ← Category.assoc, ha, ih]

section
variable {S t} {U V : Etale S}

def MorphismFamily.pull (u : V ⟶ U) (a : MorphismFamily S t U) : MorphismFamily S t V :=
  ⟨fun n ↦ u ≫ a.val n, fun i j h ↦ by rw [Category.assoc, a.property i j h]⟩

/-- A compatible system of full frames with locally varying finite rank. -/
def FrameFamily (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) (p : ℕ) (U : Etale S) :=
  {a : ∀ n, RankFrame (L n) p n U //
    ∀ n j, (f n).hom.app (op U) ((a (n+1)).val j) = (a n).val j}

def FrameFamily.pull {L : ℕ → AbSheaf (S := S)} {f : ∀ n, L (n+1) ⟶ L n}
    {p : ℕ} (u : V ⟶ U) (a : FrameFamily L f p U) : FrameFamily L f p V := by
  refine ⟨fun n ↦ rankPull u (a.val n), ?_⟩
  intro n j
  change (f n).hom.app (op V) ((L (n+1)).obj.map u.op ((a.val (n+1)).val j)) =
    (L n).obj.map u.op ((a.val n).val j)
  rw [← AddCommGrpCat.comp_apply, (f n).hom.naturality, AddCommGrpCat.comp_apply, a.property n j]

end

variable (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n) {p : ℕ}
    (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ RankFrame (L n) p n U)
    (hc : ∀ n U (a : U ⟶ obj (standard S (B (n+1)))) j,
      (φ n U (a ≫ transition t S n (n+1) (Nat.le_succ _))).val j =
        (f n).hom.app (op U) ((φ (n+1) U a).val j))

/-- Compatible morphisms to the finite levels classify compatible frames. -/
def frameFamilies (U : Etale S) : MorphismFamily S t U ≃ FrameFamily L f p U where
  toFun a := ⟨fun n ↦ φ n U (a.val n), fun n j ↦ by
    rw [← hc, a.property]⟩
  invFun a := ⟨fun n ↦ (φ n U).symm (a.val n), family_of_steps S t _ (by
    intro n
    apply (φ n U).injective
    rw [Equiv.apply_symm_apply]
    refine Subtype.ext <| funext fun j ↦ ?_
    rw [hc, Equiv.apply_symm_apply, a.property])⟩
  left_inv a := Subtype.ext <| funext fun n ↦ (φ n U).symm_apply_apply (a.val n)
  right_inv a := Subtype.ext <| funext fun n ↦ (φ n U).apply_symm_apply (a.val n)

theorem frameFamilies_apply (U : Etale S) (a : MorphismFamily S t U) (n : ℕ) :
    (frameFamilies S t L f φ hc U a).val n = φ n U (a.val n) := rfl

theorem frameFamilies_symm_apply (U : Etale S) (a : FrameFamily L f p U) (n : ℕ) :
    ((frameFamilies S t L f φ hc U).symm a).val n = (φ n U).symm (a.val n) := rfl

variable (hn : ∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
    φ n V (u ≫ a) = rankPull u (φ n U a))

include hn in
theorem frameFamilies_natural {U V : Etale S} (u : V ⟶ U) (a : MorphismFamily S t U) :
    frameFamilies S t L f φ hc V (MorphismFamily.pull u a) =
      FrameFamily.pull u (frameFamilies S t L f φ hc U a) :=
  Subtype.ext <| funext fun n ↦ hn n U V u (a.val n)

include hn in
theorem frameFamilies_symm_natural {U V : Etale S} (u : V ⟶ U) (a : FrameFamily L f p U) :
    (frameFamilies S t L f φ hc V).symm (FrameFamily.pull u a) =
      MorphismFamily.pull u ((frameFamilies S t L f φ hc U).symm a) := by
  apply (frameFamilies S t L f φ hc V).injective
  rw [Equiv.apply_symm_apply, frameFamilies_natural S t L f φ hc hn, Equiv.apply_symm_apply]

end ScottishEighteen.Affinoid
end
