module
public import LocalPerfectoid.Questions.Q25.PowerCover
public import LocalPerfectoid.Questions.Q25.PathBound

/-! # Common representatives of sections on an inverse path space -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

open CategoryTheory Opposite

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)
    (w : aff S Q hQ ⟶ Y)

/-- An open of a finite stage containing the projection of the indicated paths. -/
structure Stage (X : PreAdicSpace.{0}) {f : X → X} (M : Set (Paths f)) where
  i : ℕ
  U : Opens X
  contains : ∀ x ∈ M, x.val i ∈ U

abbrev Stage.Sec {f : X → X} {M : Set (Paths f)} (r : Stage X M) :=
  X.toRingPresheafedSpace.presheaf.obj (op r.U)

/-- Passage to a later stage and a possibly smaller open. -/
structure Restricts (F : X ⟶ X) {M : Set (Paths F.base)} (r s : Stage X M) where
  k : ℕ
  eq : s.i = r.i + k
  le : s.U ≤ (Opens.map (iterateMap F k).base).obj r.U

abbrev Restricts.pull {M : Set (Paths F.base)} {r s : Stage X M} (h : Restricts F r s) :
    r.Sec →+* s.Sec :=
  ((iterateMap F h.k).c.app (op r.U) ≫
    X.toPresheafedSpace.presheaf.map (homOfLE h.le).op).hom.val

theorem induced_comp (g : Z ⟶ Y) (l : Y ⟶ X) (j : Z ⟶ X) (e : g ≫ l = j)
    (U : Opens X) (V : Opens Y) (i : V ≤ (Opens.map l.base).obj U)
    (hU : ⊤ ≤ (Opens.map j.base).obj U) (hV : ⊤ ≤ (Opens.map g.base).obj V)
    (a : X.toRingPresheafedSpace.presheaf.obj (op U)) :
    induced g V hV ((l.c.app (op U) ≫ Y.toPresheafedSpace.presheaf.map (homOfLE i).op).hom.val a) =
      induced j U hU a := by
  subst j
  have he : (l.c.app (op U) ≫ Y.toPresheafedSpace.presheaf.map (homOfLE i).op) ≫
      g.c.app (op V) ≫ Z.toPresheafedSpace.presheaf.map (homOfLE hV).op =
      (g ≫ l).c.app (op U) ≫ Z.toPresheafedSpace.presheaf.map (homOfLE hU).op := by
    erw [Category.assoc, ← Category.assoc (Y.toPresheafedSpace.presheaf.map (homOfLE i).op),
      g.c.naturality, Category.assoc, TopCat.Presheaf.pushforward_obj_map, ← Functor.map_comp]
    rfl
  exact congrArg (fun u ↦ u.hom.val a) he

local notation "M" => pathsOf S Q hQ T w
local notation "I" => presentationLimitPreAdicSpaceTopIso Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem on_stage (r : Stage X M) :
    ⊤ ≤ (Opens.map (w ≫ T.level r.i).base).obj r.U := by
  intro z _
  have hz : (T.points (w.base z)).val r.i ∈ r.U := r.contains _ ⟨z, rfl⟩
  rw [T.at_level] at hz
  exact hz

abbrev stageMap (r : Stage X M) : r.Sec →+* B :=
  pullToChart S Q hQ (w ≫ T.level r.i) r.U (on_stage S Q hQ T w r)

theorem stage_pull {r s : Stage X M} (h : Restricts F r s) (a : r.Sec) :
    stageMap S Q hQ T w s (h.pull a) = stageMap S Q hQ T w r a := by
  apply congrArg (I).hom.val
  exact induced_comp _ (iterateMap F h.k) _ (by rw [h.eq, Category.assoc, T.advance])
    _ _ h.le _ _ a

theorem stage_mem (r : Stage X M) (a : r.Sec) :
    stageMap S Q hQ T w r a ∈ T.levelValues S Q hQ w :=
  ⟨_, Set.mem_iUnion.mpr ⟨r.i, r.U, on_stage S Q hQ T w r, a, rfl⟩, rfl⟩

theorem stage_repr {x : B} (hx : x ∈ T.levelValues S Q hQ w) :
    ∃ r : Stage X M, ∃ a : r.Sec, stageMap S Q hQ T w r a = x := by
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨i, U, hU, a, rfl⟩ := Set.mem_iUnion.mp hb
  exact ⟨⟨i, U, by rintro _ ⟨z, rfl⟩; exact path_mem S Q hQ T w i U hU z⟩, a, rfl⟩

/-- Any one finite-level section is simultaneously expressible with every section
of a prescribed stage, by a single refinement of that stage. -/
theorem stage_extend (r : Stage X M) {x : B} (hx : x ∈ T.levelValues S Q hQ w) :
    ∃ (s : Stage X M) (_ : Restricts F r s) (a : s.Sec), stageMap S Q hQ T w s a = x := by
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
  obtain ⟨V, hV, z, hz⟩ := image_mono T w (Nat.le_add_left i r.i) hi
  let l := iterateMap F i
  let U := (Opens.map l.base).obj r.U ⊓ V
  have hU : ⊤ ≤ (Opens.map (w ≫ T.level (r.i + i)).base).obj U := by
    intro t ht
    refine ⟨?_, hV ht⟩
    change ((w ≫ T.level (r.i + i)) ≫ iterateMap F i).base t ∈ r.U
    rw [Category.assoc, T.advance]
    exact on_stage S Q hQ T w r ht
  let s : Stage X M := ⟨r.i + i, U, by
    rintro _ ⟨t, rfl⟩
    exact path_mem S Q hQ T w _ U hU t⟩
  refine ⟨s, ⟨i, rfl, inf_le_left⟩, X.toRingPresheafedSpace.presheaf.map
    (homOfLE (show U ≤ V from inf_le_right)).op z, ?_⟩
  exact congrArg (I).hom.val ((induced_res _ _ hV hU inf_le_right z).trans hz)

/-- All the entries of an arbitrary finite tuple have representatives
on a single open of one stage. -/
theorem simultaneous {E : Set B} (h : E.Finite) (he : E ⊆ T.levelValues S Q hQ w) :
    ∃ r : Stage X M, E ⊆ Set.range (stageMap S Q hQ T w r) := by
  classical
  induction E, h using Set.Finite.induction_on with
  | empty => exact ⟨⟨0, ⊤, fun _ _ ↦ Opens.mem_top _⟩, Set.empty_subset _⟩
  | @insert x E hx hE ih =>
    obtain ⟨r, hr⟩ := ih (Set.Subset.trans (Set.subset_insert x E) he)
    obtain ⟨s, h, a, ha⟩ := stage_extend S Q hQ T w r (he (Set.mem_insert x E))
    refine ⟨s, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := hr hy
    exact ⟨h.pull b, stage_pull S Q hQ T w h b⟩

end ScottishTwentyFive.Eventual.Rigid
end
