module
public import LocalPerfectoid.Questions.Q25.PathDensity

/-! # Pullbacks from opens and compatibility on smaller cone charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1400000

variable {X Y Z : PreAdicSpace.{0}}

variable {D E : PreAdicSpace.{0}}

def SharesSections (f : Z ⟶ Y) (L : ℕ → (Y ⟶ X)) (M : ℕ → (Z ⟶ X)) : Prop :=
  ∀ (n : ℕ) (U : Opens X) (h : ⊤ ≤ (Opens.map (L n).base).obj U)
    (k : ⊤ ≤ (Opens.map (M n).base).obj U)
    (a : X.toRingPresheafedSpace.presheaf.obj (op U)),
    f.appTop (induced (L n) U h a) = induced (M n) U k a

theorem subset_stage (F : X ⟶ X)
    (L : ℕ → (Y ⟶ X)) (M : ℕ → (Z ⟶ X))
    (u : Y → Paths F.base) (v : Z → Paths F.base)
    (hul : ∀ x n, (u x).val n = (L n).base x)
    (hvm : ∀ y n, (v y).val n = (M n).base y)
    (hs : Set.range v ⊆ Set.range u) (n : ℕ) :
    Set.range (M n).base ⊆ Set.range (L n).base := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨y,hy⟩ := hs (Set.mem_range_self z)
  exact ⟨y,by rw [←hul,←hvm,hy]⟩

theorem bound_of_subset {g : Y ⟶ X} {f : Z ⟶ X} {U : Opens X}
    (hs : Set.range f.base ⊆ Set.range g.base)
    (h : ⊤ ≤ (Opens.map g.base).obj U) : ⊤ ≤ (Opens.map f.base).obj U := by
  intro z _
  obtain ⟨y,hy⟩ := hs (Set.mem_range_self z)
  change f.base z ∈ U
  rw [←hy]
  exact h (show y ∈ ⊤ from trivial)

theorem bound_precompose {g : Y ⟶ X} (f : Z ⟶ Y) {U : Opens X}
    (h : ⊤ ≤ (Opens.map g.base).obj U) :
    ⊤ ≤ (Opens.map (f ≫ g).base).obj U :=
  fun z _ ↦ h (show f.base z ∈ ⊤ from trivial)

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
/-- Over one usable target open, evaluation on ambient sections gives
the required equality at this stage. -/
theorem SharesSections.stage (hZ : isSheafy Z) (w : aff S Q hQ ⟶ X) [IsOpenImmersion w]
    {L : ℕ → (Y ⟶ X)} {M : ℕ → (Z ⟶ X)} {f : Z ⟶ Y} (hf : SharesSections f L M)
    (n : ℕ) (hw : Set.range (L n).base ⊆ Set.range w.base)
    (hs : Set.range (M n).base ⊆ Set.range (L n).base) : f ≫ L n = M n := by
  have hfw : Set.range (f ≫ L n).base ⊆ Set.range w.base := by
    rintro _ ⟨z,rfl⟩
    exact hw (Set.mem_range_self (f.base z))
  refine common_unique S Q hQ hZ w hfw (hs.trans hw) ?_
  intro U hu h₁ h₂
  have hb : ⊤ ≤ (Opens.map (L n).base).obj U :=
    fun y _ ↦ hu (hw (Set.mem_range_self y))
  exact RingHom.ext fun a ↦ (appTop_induced f (L n) U hb h₁ a).symm.trans
    (hf n U hb h₂ a)

/-- New lifts obtained after shrinking both charts agree with the old lift.
The full strength of a global equality of the stage morphisms is unnecessary. -/
theorem SharesSections.compatible (hE : isSheafy E)
    {L : ℕ → (aff S Q hQ ⟶ X)} {M : ℕ → (Z ⟶ X)}
    {f : Z ⟶ aff S Q hQ} (hf : SharesSections f L M)
    (hd : Dense (⋃ n, imageSections (L n)))
    (hs : ∀ n, Set.range (M n).base ⊆ Set.range (L n).base)
    (j : D ⟶ aff S Q hQ) (k : E ⟶ Z) {a : E ⟶ D}
    (ha : SharesSections a (fun n ↦ j ≫ L n) (fun n ↦ k ≫ M n)) :
    k ≫ f = a ≫ j := by
  apply presentationLimitAppTop_injective Q _ S.isRingOfIntegralElements.isPowerBounded_of_mem hQ hE
  have h : (k ≫ f).appTop = (a ≫ j).appTop := by
    apply RingHom.ext
    intro s
    refine closure_minimal ?_ (isClosed_eq (k ≫ f).continuous_appTop
      (a ≫ j).continuous_appTop) (hd s)
    intro t ht
    obtain ⟨n,V,hV,z,rfl⟩ := Set.mem_iUnion.mp ht
    have hM := bound_of_subset (hs n) hV
    change (k ≫ f).appTop (induced (L n) V hV z) = (a ≫ j).appTop (induced (L n) V hV z)
    rw [PreAdicSpace.Hom.appTop_comp,PreAdicSpace.Hom.appTop_comp,
      RingHom.comp_apply,RingHom.comp_apply]
    erw [hf n V hV hM z,
      appTop_induced k (M n) V hM (bound_precompose k hM) z,
      appTop_induced j (L n) V hV (bound_precompose j hV) z]
    exact (ha n V (bound_precompose j hV) (bound_precompose k hM) z).symm
  rw [presentationLimitAppTop_eq_appTop_comp,presentationLimitAppTop_eq_appTop_comp,h]

end ScottishTwentyFive.Eventual.Rigid
end
