module
public import LocalPerfectoid.Questions.Q25.Overlaps

/-! # Constructing the transitions and triple cocycle -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid.PathAtlas

open TauCeti CategoryTheory Limits Topology TopologicalSpace PreAdicSpace
open PreAdicSpace.IsOpenImmersion

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {I : Type} (D : PathAtlas F I)
    (i j k : I) {W : PreAdicSpace.{0}}

theorem eq_path (a : W ⟶ D.A i) (b : W ⟶ D.A j)
    (h : ∀ n, a ≫ D.L i n = b ≫ D.L j n) (w : W) :
    D.u i (a.base w) = D.u j (b.base w) := by
  apply Subtype.ext
  funext n
  rw [D.hl, D.hl]
  exact congrArg (fun m ↦ m.base w) (h n)

theorem factor (a : W ⟶ D.A i) (b : W ⟶ D.A j)
    (h : ∀ n, a ≫ D.L i n = b ≫ D.L j n) :
    ∃ v : W ⟶ D.V i j, v ≫ D.inc i j = a := by
  have hm : Set.range a.base ⊆ Set.range (D.inc i j).base := by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨a.base w, b.base w, (D.eq_path i j a b h w).symm⟩, rfl⟩
  exact ⟨lift _ _ hm, lift_fac _ _ hm⟩

theorem inc_iso : IsIso (D.inc i i) := by
  obtain ⟨v, hv⟩ := D.factor i i (𝟙 _) (𝟙 _) (fun _ ↦ rfl)
  exact ⟨v, (cancel_mono (D.inc i i)).mp (by rw [Category.assoc, hv, Category.comp_id,
    Category.id_comp]), hv⟩

theorem transition_exists : ∃ v : D.V i j ⟶ D.V j i, ∀ n,
    v ≫ D.inc j i ≫ D.L j n = D.inc i j ≫ D.L i n := by
  obtain ⟨a, ha⟩ := D.other i j
  obtain ⟨v, hv⟩ := D.factor j i a _ ha
  exact ⟨v, fun n ↦ by rw [← Category.assoc, hv, ha]⟩

def turn : D.V i j ⟶ D.V j i := (D.transition_exists i j).choose

theorem turn_level (n : ℕ) :
    D.turn i j ≫ D.inc j i ≫ D.L j n = D.inc i j ≫ D.L i n :=
  (D.transition_exists i j).choose_spec n

theorem turn_id : D.turn i i = 𝟙 _ := by
  apply (cancel_mono (D.inc i i)).mp
  rw [Category.id_comp]
  apply D.uniq i i (D.inc i i)
  · intro n; rw [Category.assoc, D.turn_level]
  · exact fun _ ↦ rfl

abbrev triple := pullback (D.inc i j) (D.inc i k)
abbrev projection : D.triple i j k ⟶ D.A i :=
  pullback.fst (D.inc i j) (D.inc i k) ≫ D.inc i j

theorem rotate_exists : ∃ v : D.triple i j k ⟶ D.triple j k i,
    v ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.turn i j := by
  let x := pullback.fst (D.inc i j) (D.inc i k)
  let y := pullback.snd (D.inc i j) (D.inc i k)
  let a := x ≫ D.turn i j ≫ D.inc j i
  let b := y ≫ D.turn i k ≫ D.inc k i
  have h (n) : a ≫ D.L j n = b ≫ D.L k n := by
    unfold a b
    simp only [Category.assoc, D.turn_level]
    exact pullback.condition_assoc _
  obtain ⟨v, hv⟩ := D.factor j k a b h
  have eq : v ≫ D.inc j k = (x ≫ D.turn i j) ≫ D.inc j i := by
    rw [Category.assoc]; exact hv
  exact ⟨pullback.lift _ _ eq, pullback.lift_snd _ _ _⟩

def rotate : D.triple i j k ⟶ D.triple j k i := (D.rotate_exists i j k).choose

theorem rotate_snd :
    D.rotate i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.turn i j :=
  (D.rotate_exists i j k).choose_spec

theorem rotate_level (n : ℕ) :
    D.rotate i j k ≫ D.projection j k i ≫ D.L j n = D.projection i j k ≫ D.L i n := by
  unfold projection
  rw [pullback.condition, Category.assoc (pullback.snd _ _), ← Category.assoc,
    D.rotate_snd, Category.assoc, D.turn_level, Category.assoc]

theorem rotate_cycle :
    D.rotate i j k ≫ D.rotate j k i ≫ D.rotate k i j = 𝟙 _ := by
  apply (cancel_mono (D.projection i j k)).mp
  rw [Category.id_comp]
  apply D.uniq i i (D.projection i j k)
  · intro n
    rw [Category.assoc _ (D.projection i j k), Category.assoc (D.rotate i j k),
      Category.assoc (D.rotate j k i), D.rotate_level, D.rotate_level, D.rotate_level]
  · exact fun _ ↦ rfl

/-- A genuine gluing datum on the category of pre-adic spaces. -/
def datum : PreAdicSpace.GlueData.{0} where
  J := I
  U := D.A
  V v := D.V v.1 v.2
  f := D.inc
  f_id := D.inc_iso
  f_open := by intros; infer_instance
  t := D.turn
  t_id := D.turn_id
  t' := D.rotate
  t_fac := D.rotate_snd
  cocycle := D.rotate_cycle

end ScottishTwentyFive.Eventual.Rigid.PathAtlas
end
