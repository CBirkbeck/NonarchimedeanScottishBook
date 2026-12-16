module
public import LocalPerfectoid.Questions.Q25.Stage

/-! # Directedness of finite stages on an arbitrary set of paths -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

set_option maxHeartbeats 1800000


open Opposite

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} {P : Set (Paths F.base)}

theorem stage_directed (r s : Stage X P) :
    ∃ t : Stage X P, Nonempty (Restricts F r t) ∧ Nonempty (Restricts F s t) := by
  let U := (Opens.map (iterateMap F s.i).base).obj r.U ⊓
    (Opens.map (iterateMap F r.i).base).obj s.U
  have aux (r : Stage X P) (x : Paths F.base) (hx : x ∈ P) (k : ℕ) :
      x.val (r.i+k) ∈ (Opens.map (iterateMap F k).base).obj r.U := by
    change (iterateMap F k).base _ ∈ r.U
    have he := rewind F.base x r.i (r.i+k) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at he
    rw [iterate_base,he]
    exact r.contains _ hx
  have hU : ∀ x ∈ P, x.val (r.i+s.i) ∈ U := by
    intro x hx
    exact ⟨aux r x hx s.i,by rw [Nat.add_comm]; exact aux s x hx r.i⟩
  exact ⟨⟨_,U,hU⟩,⟨⟨s.i,rfl,inf_le_left⟩⟩,⟨⟨r.i,Nat.add_comm _ _,inf_le_right⟩⟩⟩

variable (F) (L : ℕ → (Y ⟶ X)) (hL : ∀ n, L (n+1) ≫ F = L n)

include hL in
theorem levels_advance (i k : ℕ) : L (i+k) ≫ iterateMap F k = L i := by
  induction k with
  | zero => rw [iterateMap,Category.comp_id,Nat.add_zero]
  | succ k ih => rw [iterateMap,← Category.assoc,Nat.add_succ,hL,ih]

def familyPath (y : Y) : Paths F.base :=
  ⟨fun n ↦ (L n).base y,fun n ↦ by
    change (L (n+1) ≫ F).base y = _
    rw [hL]⟩

local notation "A" => Stage X (Set.range (familyPath F L hL))

abbrev familyMap (r : A) : r.Sec →+* SpaceSections Y :=
  induced (L r.i) r.U (fun y _ ↦ r.contains _ ⟨y,rfl⟩)

theorem family_pull {r s : A} (k : Restricts F r s) (a : r.Sec) :
    familyMap F L hL s (k.pull a) = familyMap F L hL r a :=
  induced_comp _ (iterateMap F k.k) _ (by rw [k.eq,levels_advance F L hL])
    _ _ k.le _ _ a


end ScottishTwentyFive.Eventual.Rigid
end
