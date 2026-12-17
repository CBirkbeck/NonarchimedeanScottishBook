module

public import LocalPerfectoid.Questions.Q18.LocalSystem

/-! # The sheaf of frames on the small étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames
variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V Z : Etale S} {p d n : ℕ}
def IsBasis (p n : ℕ) (m : Fin d → Vectors p d n) : Prop :=
  ∃ σ : Vectors p d n ≃+ Vectors p d n, ∀ j, m j = σ (Pi.single j 1)

/-- Test a tuple on all nonempty trivializing étale objects where its
coordinates are constant. This is equivalent to testing pointwise in
every trivialization by restricting to the clopen fibres. -/
def FrameTest (L : AbSheaf (S := S)) (p d n : ℕ) (U : Etale S)
    (w : Fin d → Sections L U) : Prop :=
  ∀ ⦃V : Etale S⦄ (a : V ⟶ U) (e : Trivialization L V (Vectors p d n))
    (m : Fin d → Vectors p d n), Nonempty (space V).obj →
      (∀ j, L.obj.map a.op (w j) = e.sectionMap (𝟙 V) (m j)) → IsBasis p n m

def FullFrame (L : AbSheaf (S := S)) (p d n : ℕ) (U : Etale S) :=
  {w : Fin d → Sections L U // FrameTest L p d n U w}

def pullFrame (a : V ⟶ U) (w : FullFrame L p d n U) : FullFrame L p d n V := by
  refine ⟨fun j ↦ L.obj.map a.op (w.val j), fun Z b e m hn h ↦ w.property (b ≫ a) e m hn ?_⟩
  intro j
  rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  exact h j

def frames (L : AbSheaf (S := S)) (p d n : ℕ) : (Etale S)ᵒᵖ ⥤ Type where
  obj U := FullFrame L p d n U.unop
  map a := TypeCat.ofHom (pullFrame a.unop)
  map_id U := by
    ext w : 3
    refine Subtype.ext <| funext fun j ↦ ?_
    change L.obj.map (𝟙 U) (w.val j) = w.val j
    rw [L.obj.map_id]; rfl
  map_comp a b := by
    ext w : 3
    refine Subtype.ext <| funext fun j ↦ ?_
    change L.obj.map (a ≫ b) (w.val j) = L.obj.map b (L.obj.map a (w.val j))
    rw [L.obj.map_comp, AddCommGrpCat.comp_apply]

theorem covered_basis (e : Trivialization L V (Vectors p d n)) (hn : Nonempty (space V).obj)
    (m : Fin d → Vectors p d n) {D : Sieve V} (hd : D ∈ etaleSite S V)
    (h : ∀ ⦃Z : Etale S⦄ (a : Z ⟶ V), D a → Nonempty (space Z).obj → IsBasis p n m) :
    IsBasis p n m := by
  by_cases hu : ∀ j, m j = Pi.single j 1
  · exact ⟨AddEquiv.refl _, hu⟩
  push Not at hu
  obtain ⟨j, hj⟩ := hu
  by_contra hb
  apply hj
  apply e.section_inj (𝟙 _)
  apply ((forget_sheaf L) D hd).isSeparatedFor.ext
  intro Z a ha
  have : IsEmpty (space Z).obj := not_nonempty_iff.mp (fun hz ↦ hb (h a ha hz))
  exact (empty_section (forget_sheaf L) Z).unique True.intro True.intro

theorem frames_sheaf (L : AbSheaf (S := S)) (p d n : ℕ) :
    Presieve.IsSheaf (etaleSite S) (frames L p d n) := by
  intro U D hd x hx
  let P : (Etale S)ᵒᵖ ⥤ Type := L.obj ⋙ forget _
  let a (j : Fin d) : Presieve.FamilyOfElements P D :=
    fun V f hf ↦ (show FullFrame L p d n V from x f hf).val j
  have ha (j : Fin d) : (a j).Compatible := by
    intro V W Z b c f g hf hg h
    exact congrArg (fun w : FullFrame L p d n Z ↦ w.val j) (hx b c hf hg h)
  choose w hw using fun j ↦ ((forget_sheaf L) D hd (a j) (ha j)).exists
  have h (j : Fin d) {V} (f : V ⟶ U) (hf : D f) :
      L.obj.map f.op (w j) = (show FullFrame L p d n V from x f hf).val j := hw j f hf
  have he : FrameTest L p d n U w := by
    intro V f e m hn hm
    apply covered_basis e hn m ((etaleSite S).pullback_stable f hd)
    intro Z b hb hz
    have h' : D (b ≫ f) := hb
    apply (show FullFrame L p d n Z from x (b ≫ f) h').property (𝟙 _) (e.pull b) m hz
    intro j
    rw [← h j (b ≫ f) h', op_id, L.obj.map_id, AddCommGrpCat.id_apply, op_comp, L.obj.map_comp,
      AddCommGrpCat.comp_apply, hm, e.section_natural, Category.comp_id]
    change e.sectionMap b (m j) = e.sectionMap (𝟙 Z ≫ b) (m j)
    rw [Category.id_comp]
  refine ⟨⟨w, he⟩, fun V f hf ↦ Subtype.ext (funext fun j ↦ h j f hf), ?_⟩
  intro t ht
  refine Subtype.ext <| funext fun j ↦ ((forget_sheaf L) D hd).isSeparatedFor.ext ?_
  intro V f hf
  exact (congrArg (fun w : FullFrame L p d n V ↦ w.val j) (ht f hf)).trans (h j f hf).symm

end ScottishEighteen.Affinoid.Site
end
