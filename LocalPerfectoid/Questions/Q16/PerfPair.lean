module
public import LocalPerfectoid.Questions.Q16.PerfGlue

/-! # Represented pairs of charts on all perfectoid tests -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory TauCeti Opposite

variable {p : ℕ} [Fact p.Prime] {J : GrothendieckTopology (Aff p)}
    (Y : Sheaf (topology J) (Type 1))

abbrev Sections (A : Aff p) := Y.obj.obj (op ((affine p).obj A))

variable {A B : Aff p} (x : Sections Y A) (y : Sections Y B)

def Agree (T : Space p) (a : T.adic ⟶ A.space) (b : T.adic ⟶ B.space) : Prop :=
  Y.obj.map (show T ⟶ (affine p).obj A from a).op x =
  Y.obj.map (show T ⟶ (affine p).obj B from b).op y

theorem agree_iff (T : Space p) (a : T.adic ⟶ A.space) (b : T.adic ⟶ B.space) :
    Agree Y x y T a b ↔ ∀ (U : Aff p) (k : U.space ⟶ T.adic),
      Agree Y x y ((affine p).obj U) (k ≫ a) (k ≫ b) := by
  have r (U : Aff p) (k : U.space ⟶ T.adic) :
      Agree Y x y ((affine p).obj U) (k ≫ a) (k ≫ b) ↔
        Y.obj.map (show (affine p).obj U ⟶ T from k).op
          (Y.obj.map (show T ⟶ (affine p).obj A from a).op x) =
        Y.obj.map (show (affine p).obj U ⟶ T from k).op
          (Y.obj.map (show T ⟶ (affine p).obj B from b).op y) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  constructor
  · intro h U k
    exact (r U k).mpr (congrArg (Y.obj.map (show (affine p).obj U ⟶ T from k).op) h)
  · intro h
    exact sections_ext T (Y := Y) (fun U k ↦ (r U k).mp (h U k))

/-- The full kernel condition on all perfectoid spaces. -/
def AtlasPair : Prop :=
  ∃ (R : Space p) (s : R.adic ⟶ A.space) (t : R.adic ⟶ B.space),
    ProEtale (B := A) s ∧ ProEtale (B := B) t ∧
    (∀ (Z : Space p) (g : Z.adic ⟶ R.adic), Agree Y x y Z (g ≫ s) (g ≫ t)) ∧
    ∀ (Z : Space p) (a : Z.adic ⟶ A.space) (b : Z.adic ⟶ B.space),
      Agree Y x y Z a b → ∃! g : Z.adic ⟶ R.adic, g ≫ s = a ∧ g ≫ t = b

def AffPair : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
    ProEtale (B := A) s ∧ ProEtale (B := B) t ∧
    (∀ (Z : Aff p) (g : Z.space ⟶ R), Agree Y x y ((affine p).obj Z) (g ≫ s) (g ≫ t)) ∧
    ∀ (Z : Aff p) (a : Z.space ⟶ A.space) (b : Z.space ⟶ B.space),
      Agree Y x y ((affine p).obj Z) a b → ∃! g : Z.space ⟶ R, g ≫ s = a ∧ g ≫ t = b

theorem pair_iff : AtlasPair Y x y ↔ AffPair Y x y := by
  constructor
  · rintro ⟨R, s, t, hs, ht, h, H⟩
    exact ⟨R.adic, s, t, hs, ht, fun Z ↦ h ((affine p).obj Z), fun Z ↦ H ((affine p).obj Z)⟩
  rintro ⟨R, s, t, hs, ht, h, H⟩
  let R' : Space p := ⟨R, fun z ↦ by
    obtain ⟨X, _, u, _, _, hu, hz, _⟩ := hs z
    exact ⟨X, u, hu, hz⟩⟩
  refine ⟨R', s, t, hs, ht, ?_, ?_⟩
  · intro Z g
    apply (agree_iff _ _ _ _ _ _).mpr
    intro U k
    erw [← Category.assoc k g s, ← Category.assoc k g t]
    exact h U (k ≫ g)
  intro Z a b e
  have H' (U : Aff p) (k : U.space ⟶ Z.adic) :=
    H U _ _ ((agree_iff _ _ _ _ _ _).mp e U k)
  unfold ExistsUnique at H'
  choose F hF uniq using H'
  have nat (U V : Aff p) (k : U.space ⟶ Z.adic) (l : V.space ⟶ U.space) :
      l ≫ F U k = F V (l ≫ k) := by
    refine uniq _ _ _ ⟨?_, ?_⟩
    · erw [Category.assoc, (hF U k).1, Category.assoc]; rfl
    · erw [Category.assoc, (hF U k).2, Category.assoc]; rfl
  obtain ⟨f, hf, _⟩ := Z.extend R F nat
  refine ⟨f, ⟨Z.ext_affine ?_, Z.ext_affine ?_⟩, ?_⟩
  · intro U k
    rw [← Category.assoc, hf]
    exact (hF U k).1
  · intro U k
    rw [← Category.assoc, hf]
    exact (hF U k).2
  intro g hg
  apply Z.ext_affine
  intro U k
  rw [hf]
  exact uniq U k _ ⟨by erw [Category.assoc, hg.1]; rfl, by erw [Category.assoc, hg.2]; rfl⟩

end ScottishSixteen.Support.Perf.Space
end
