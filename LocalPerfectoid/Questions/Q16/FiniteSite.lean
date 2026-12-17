module

public import LocalPerfectoid.Questions.Q16.SheafSheets

/-! # Covering sieves on a category of quasi-compact test spaces

The sieve form of the v-covering condition requires finite joint
surjectivity after arbitrary pullback to a test object. This formulation
uses only maps of spaces, without choosing fibre products.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Site

open CategoryTheory

variable {C : Type 1} [Category.{0} C] (U : C ⥤ Type)

def finiteCover {X : C} (R : Sieve X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (Y : I → C) (f : ∀ i, Y i ⟶ X),
    (∀ i, R (f i)) ∧ ∀ x : U.obj X, ∃ i y, U.map (f i) y = x

def topology : GrothendieckTopology C where
  sieves X := {S | ∀ (Y : C) (g : Y ⟶ X), finiteCover U (S.pullback g)}
  top_mem' X Y g := by
    refine ⟨Unit, inferInstance, fun _ ↦ Y, fun _ ↦ 𝟙 Y, fun _ ↦ trivial, fun x ↦ ⟨(), x, ?_⟩⟩
    rw [U.map_id]
    rfl
  pullback_stable' X Y S f h Z g := by
    rw [← Sieve.pullback_comp]
    exact h _ _
  transitive' X S h R e Y f := by
    obtain ⟨I, hI, A, g, hg, hs⟩ := h Y f
    have hi (i) : finiteCover U (R.pullback (g i ≫ f)) := by
      have he := e (f := g i ≫ f) (hg i) (A i) (𝟙 _)
      rwa [Sieve.pullback_id] at he
    choose J hJ B k hk ht using hi
    refine ⟨Σ i, J i, inferInstance, fun a ↦ B a.1 a.2, fun a ↦ k a.1 a.2 ≫ g a.1, ?_, ?_⟩
    · rintro ⟨i, j⟩
      change R ((k i j ≫ g i) ≫ f)
      rw [Category.assoc]
      exact hk i j
    · intro x
      obtain ⟨i, y, rfl⟩ := hs x
      obtain ⟨j, z, rfl⟩ := ht i y
      exact ⟨⟨i, j⟩, z, by rw [U.map_comp]; rfl⟩

theorem finite_of_mem {X : C} {R : Sieve X} (h : R ∈ topology U X) : finiteCover U R := by
  have hh := h X (𝟙 _)
  rwa [Sieve.pullback_id] at hh

/-- The largest Grothendieck topology for which covers have a finite
jointly surjective subfamily. -/
theorem le_topology_iff (J : GrothendieckTopology C) :
    J ≤ topology U ↔ ∀ X (R : Sieve X), R ∈ J X → finiteCover U R :=
  ⟨fun h _ _ he ↦ finite_of_mem U (h _ he),
    fun h _ _ he _ g ↦ h _ _ (J.pullback_stable g he)⟩

theorem union_mem {I : Sys} (hI : SupportIdeal I) {A : Type} [Finite A]
    (S : A → Set ℕ) (hS : ∀ a, S a ∈ I) : (⋃ a, S a) ∈ I := by
  classical
  suffices ∀ s : Finset A, (⋃ i ∈ s, S i) ∈ I by
    let _ := Fintype.ofFinite A
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hI.fin Set.finite_empty
  | @insert a s _ hs => simpa using hI.union (hS a) hs

variable {B : C} {T : Set ℕ → C} (c : ∀ S, T S ⟶ B) (J : GrothendieckTopology C)
    (hJ : J ≤ topology U) (I : Sys) (hI : SupportIdeal I)

include hJ hI in
theorem closed_of_points (u : ℕ → U.obj B)
    (hu : ∀ (S : Set ℕ) n, u n ∈ Set.range (U.map (c S)) ↔ n ∈ S)
    (S : Set ℕ) (hs : (generated c I).pullback (c S) ∈ J (T S)) : S ∈ I := by
  obtain ⟨A, hA, Y, g, hg, hc⟩ := finite_of_mem U (hJ _ hs)
  have hl (i : A) : ∃ R, R ∈ I ∧ ∃ k : Y i ⟶ T R, k ≫ c R = g i ≫ c S := by
    obtain ⟨R, hR, k, hk⟩ := hg i
    exact ⟨R, hR, k, hk⟩
  choose R hR k hk using hl
  refine hI.lower ?_ (union_mem hI R hR)
  intro n hn
  obtain ⟨x, hx⟩ := (hu S n).mpr hn
  obtain ⟨i, y, rfl⟩ := hc x
  refine Set.mem_iUnion.mpr ⟨i, (hu _ _).mp ⟨U.map (k i) y, ?_⟩⟩
  rw [← hx]
  exact (ConcreteCategory.congr_hom (by rw [← U.map_comp, hk, U.map_comp] :
    U.map (k i) ≫ U.map (c (R i)) = U.map (g i) ≫ U.map (c S)) y)

end ScottishSixteen.Support.Site
end
