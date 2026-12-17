module
public import LocalPerfectoid.Questions.Q25.Transitions

/-! # A sheafy adic cone with the full inverse-limit point space -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti CategoryTheory Limits Topology TopologicalSpace PreAdicSpace

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {I : Type}

namespace PathAtlas

variable (D : PathAtlas F I)

abbrev Y : PreAdicSpace.{0} := D.datum.toGlueData.glued

def chart (i : I) : D.A i ⟶ D.Y := D.datum.toGlueData.ι i

instance chart_open (i : I) : IsOpenImmersion (D.chart i) := D.datum.ι_isOpenImmersion i

theorem sheafy : isSheafy D.Y := D.datum.isSheafy_glued_iff.mpr D.hs

theorem adic_iff : isAdic D.Y ↔ ∀ i, isAdic (D.A i) :=
  D.datum.isAdic_glued_iff

theorem cover (y : D.Y) : ∃ i x, (D.chart i).base x = y :=
  D.datum.ι_jointly_surjective y

theorem level_exists (n : ℕ) : ∃ l : D.Y ⟶ X, ∀ i, D.chart i ≫ l = D.L i n := by
  let g : ∀ i, D.datum.U i ⟶ X := fun i ↦ D.L i n
  have hc : ∀ x : I × I, D.datum.diagram.fst x ≫ g x.1 = D.datum.diagram.snd x ≫ g x.2 := by
    rintro ⟨i, j⟩
    change D.inc i j ≫ D.L i n = (D.turn i j ≫ D.inc j i) ≫ D.L j n
    rw [Category.assoc, D.turn_level]
  exact ⟨Multicoequalizer.desc D.datum.diagram X g hc,
    fun i ↦ Multicoequalizer.π_desc D.datum.diagram X g hc i⟩

def level (n : ℕ) : D.Y ⟶ X := (D.level_exists n).choose

theorem restrict_level (n : ℕ) (i : I) : D.chart i ≫ D.level n = D.L i n :=
  (D.level_exists n).choose_spec i

theorem compat (n : ℕ) : D.level (n + 1) ≫ F = D.level n := by
  refine Multicoequalizer.hom_ext D.datum.diagram _ _ ?_
  intro i
  change I at i
  change D.chart i ≫ D.level (n + 1) ≫ F = D.chart i ≫ D.level n
  rw [← Category.assoc, D.restrict_level, D.hc, D.restrict_level]

def path (x : D.Y) : Paths F.base :=
  ⟨fun n ↦ (D.level n).base x, fun n ↦ congrArg (fun m ↦ m.base x) (D.compat n)⟩

theorem path_chart (i : I) (x : D.A i) : D.path ((D.chart i).base x) = D.u i x := by
  apply Subtype.ext
  funext n
  rw [D.hl]
  exact congrArg (fun m ↦ m.base x) (D.restrict_level n i)

theorem path_bijective : Function.Bijective D.path := by
  constructor
  · intro x y
    obtain ⟨i, a, rfl⟩ := D.cover x
    obtain ⟨j, b, rfl⟩ := D.cover y
    rw [D.path_chart, D.path_chart]
    intro he
    let z : D.V i j := ⟨a, b, he.symm⟩
    have ht : (D.turn i j ≫ D.inc j i).base z = b := by
      apply (D.hu j).injective
      have h (n) : (D.turn i j ≫ D.inc j i) ≫ D.L j n = D.inc i j ≫ D.L i n := by
        rw [Category.assoc, D.turn_level]
      exact (D.eq_path j i _ _ h z).trans he
    have h : D.turn i j ≫ D.inc j i ≫ D.chart j = D.inc i j ≫ D.chart i :=
      D.datum.toGlueData.glue_condition i j
    exact (congrArg (fun m ↦ m.base z) h).symm.trans (congrArg (D.chart j).base ht)
  · intro p
    obtain ⟨i, x, rfl⟩ := D.hcov p
    exact ⟨_, D.path_chart i x⟩

theorem path_open : IsOpenMap D.path := by
  intro S hS
  have he : D.path '' S = ⋃ i, D.u i '' ((D.chart i).base ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, x, rfl⟩ := D.cover y
      exact Set.mem_iUnion.mpr ⟨i, x, hy, (D.path_chart i x).symm⟩
    · intro h
      obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨_, hx, D.path_chart i x⟩
  rw [he]
  exact isOpen_iUnion fun i ↦ (D.hu i).isOpenMap _ (hS.preimage
    (D.chart i).base.hom.continuous)

theorem path_continuous : Continuous D.path :=
  (continuous_pi fun n ↦ (D.level n).base.hom.continuous).subtype_mk _

def cone : PathCone F D.Y where
  level := D.level
  compat := D.compat
  points := (Equiv.ofBijective D.path D.path_bijective).toHomeomorphOfContinuousOpen
    D.path_continuous D.path_open
  at_level := fun _ _ ↦ rfl

end PathAtlas

/-- Construct a sheafy pre-adic space with precisely the desired path
space and compatible level maps. The only compatibility required of the
local lifts is uniqueness over the tower on open subspaces. -/
theorem glue_paths (F : X ⟶ X) {I : Type} (A : I → PreAdicSpace.{0})
    (hs : ∀ i, isSheafy (A i)) (L : ∀ i, ℕ → (A i ⟶ X))
    (hc : ∀ i n, L i (n + 1) ≫ F = L i n) (u : ∀ i, A i → Paths F.base)
    (hu : ∀ i, IsOpenEmbedding (u i))
    (hl : ∀ i x n, (u i x).val n = (L i n).base x)
    (hcov : ∀ p, ∃ i x, u i x = p)
    (hex : ∀ i j x y, u i x = u j y → ∃ W : Opens (A i), x ∈ W ∧
      ∃ f : (A i).restrict W.isOpenEmbedding ⟶ A j,
        ∀ n, f ≫ L j n = (A i).ofRestrict W.isOpenEmbedding ≫ L i n)
    (huniq : ∀ i j (W : Opens (A i)) (f g : (A i).restrict W.isOpenEmbedding ⟶ A j),
      (∀ n, f ≫ L j n = (A i).ofRestrict W.isOpenEmbedding ≫ L i n) →
      (∀ n, g ≫ L j n = (A i).ofRestrict W.isOpenEmbedding ≫ L i n) → f = g) :
    ∃ (Y : PreAdicSpace.{0}) (_ : isSheafy Y) (T : PathCone F Y) (ι : ∀ i, A i ⟶ Y),
      (∀ i, IsOpenImmersion (ι i)) ∧ (∀ i n, ι i ≫ T.level n = L i n) ∧
      (∀ y : Y, ∃ i x, (ι i).base x = y) := by
  let D : PathAtlas F I := ⟨A, hs, L, hc, u, hu, hl, hcov, hex, huniq⟩
  exact ⟨D.Y, D.sheafy, D.cone, D.chart, D.chart_open, fun i n ↦ D.restrict_level n i, D.cover⟩

end ScottishTwentyFive.Eventual.Rigid
end
