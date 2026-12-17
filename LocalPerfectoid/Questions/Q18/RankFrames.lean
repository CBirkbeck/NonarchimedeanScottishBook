module
public import LocalPerfectoid.Questions.Q18.QuotientReduction

/-! # Analytic frames of locally varying finite rank -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

variable {L K : AbSheaf (S := S)} {p d n : ℕ}

theorem same_rank [hp : Fact p.Prime] {r : ℕ}
    (e : Trivialization L U (Vectors p d n)) (g : Trivialization L V (Vectors p r n))
    (a : W ⟶ U) (b : W ⟶ V) (x : (space W).obj) : d = r := by
  have h := Fintype.card_congr (compare e g a b x).toEquiv
  simp only [Vectors, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact (pow_right_strictMono₀ (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n))).injective h

/-- Tuples indexed by the naturals encode frames of variable finite rank.
On every test of rank d the first d entries are a frame and the others vanish. -/
def RankTest (L : AbSheaf (S := S)) (p n : ℕ) (U : Etale S)
    (w : ℕ → Sections L U) : Prop :=
  (∀ d, FrameTest L p d n U (fun j ↦ w j)) ∧
  ∀ ⦃V : Etale S⦄ (a : V ⟶ U) ⦃d : ℕ⦄ (_ : Trivialization L V (Vectors p d n))
    (j : ℕ), d ≤ j → L.obj.map a.op (w j) = 0

def RankFrame (L : AbSheaf (S := S)) (p n : ℕ) (U : Etale S) :=
  {w : ℕ → Sections L U // RankTest L p n U w}

def rankPull (a : V ⟶ U) (w : RankFrame L p n U) : RankFrame L p n V := by
  refine ⟨fun j ↦ L.obj.map a.op (w.val j), fun d ↦
    (pullFrame a (⟨_, w.property.1 d⟩ : FullFrame L p d n U)).property, ?_⟩
  intro W b d e j hj
  have he := w.property.2 (b ≫ a) e j hj
  rwa [op_comp, L.obj.map_comp, AddCommGrpCat.comp_apply] at he

def rankFrames (L : AbSheaf (S := S)) (p n : ℕ) : (Etale S)ᵒᵖ ⥤ Type where
  obj U := RankFrame L p n U.unop
  map a := TypeCat.ofHom (rankPull a.unop)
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

def truncateFrame (d : ℕ) (w : RankFrame L p n U) : FullFrame L p d n U :=
  ⟨_, w.property.1 d⟩

theorem frame_tail (e : Trivialization L U (Vectors p d n)) (w : RankFrame L p n U)
    (j : ℕ) (hj : d ≤ j) : w.val j = 0 := by
  have he := w.property.2 (𝟙 U) e j hj
  rwa [op_id, L.obj.map_id, AddCommGrpCat.id_apply] at he

def padFrame [Fact p.Prime] (e : Trivialization L U (Vectors p d n))
    (w : FullFrame L p d n U) : RankFrame L p n U := by
  let v : ℕ → Sections L U := fun j ↦ if h : j < d then w.val ⟨j, h⟩ else 0
  refine ⟨v, ?_, ?_⟩
  · intro k V a g m hv h
    obtain ⟨x⟩ := hv
    have hk := same_rank e g a (𝟙 V) x
    subst k
    apply w.property a g m ⟨x⟩
    intro j
    simpa only [v, dite_eq_left j.isLt] using h j
  · intro V a k g j hj
    rcases isEmpty_or_nonempty (space V).obj with hv | hv
    · exact (empty_section (forget_sheaf L) V).unique True.intro True.intro
    have hk := same_rank e g a (𝟙 V) hv.some
    rw [show v j = 0 from dite_eq_right (by omega), map_zero]

def rankEquiv [Fact p.Prime] (e : Trivialization L U (Vectors p d n)) :
    RankFrame L p n U ≃ FullFrame L p d n U where
  toFun := truncateFrame d
  invFun := padFrame e
  left_inv w := by
    refine Subtype.ext <| funext fun j ↦ ?_
    change (if _ : j < d then w.val j else 0) = w.val j
    split
    · rfl
    · exact (frame_tail e w _ (by omega)).symm
  right_inv w := by
    refine Subtype.ext <| funext fun j ↦ ?_
    change (if h : j.val < d then w.val ⟨j.val, h⟩ else 0) = _
    rw [dite_eq_left j.isLt]

def rankLabels [Fact p.Prime] (e : Trivialization L U (Vectors p d n)) :
    SetLabels (rankFrames L p n) U (Bases p d n) where
  coordinates a := (rankEquiv (e.pull a)).trans ((frameLabels e).coordinates a)
  natural a b w x := Subtype.ext (funext fun j ↦
    e.natural a b ((show RankFrame L p n _ from w).val j) x)

theorem rank_sheaf (L : AbSheaf (S := S)) (p n : ℕ) :
    Presieve.IsSheaf (etaleSite S) (rankFrames L p n) := by
  intro U D hd x hx
  let P : (Etale S)ᵒᵖ ⥤ Type := L.obj ⋙ forget _
  let a (j : ℕ) : Presieve.FamilyOfElements P D :=
    fun V f hf ↦ (show RankFrame L p n V from x f hf).val j
  have ha (j : ℕ) : (a j).Compatible := by
    intro V W Z b c f g hf hg h
    exact congrArg (fun w : RankFrame L p n Z ↦ w.val j) (hx b c hf hg h)
  choose w hw using fun j ↦ ((forget_sheaf L) D hd (a j) (ha j)).exists
  have h (j : ℕ) {V} (f : V ⟶ U) (hf : D f) :
      L.obj.map f.op (w j) = (show RankFrame L p n V from x f hf).val j := hw j f hf
  have he : RankTest L p n U w := by
    constructor
    · intro d V f e m hn hm
      apply covered_basis e hn m ((etaleSite S).pullback_stable f hd)
      intro Z b hb hz
      have h' : D (b ≫ f) := hb
      apply (show RankFrame L p n Z from x (b ≫ f) h').property.1 d (𝟙 _) (e.pull b) m hz
      intro j
      change L.obj.map (𝟙 Z).op ((show RankFrame L p n Z from x (b ≫ f) h').val j) = _
      rw [← h j (b ≫ f) h', op_id, L.obj.map_id, AddCommGrpCat.id_apply, op_comp, L.obj.map_comp,
        AddCommGrpCat.comp_apply, hm j, e.section_natural, Category.comp_id]
      change e.sectionMap b _ = e.sectionMap (𝟙 Z ≫ b) _
      rw [Category.id_comp]
    · intro V f d e j hj
      apply ((forget_sheaf L) _ ((etaleSite S).pullback_stable f hd)).isSeparatedFor.ext
      intro Z b hb
      have h' : D (b ≫ f) := hb
      change L.obj.map b.op (L.obj.map f.op (w j)) = L.obj.map b.op 0
      rw [map_zero, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, h j _ h']
      exact frame_tail (e.pull b) (show RankFrame L p n Z from x (b ≫ f) h') j hj
  refine ⟨⟨w, he⟩, fun V f hf ↦ Subtype.ext (funext fun j ↦ h j f hf), ?_⟩
  intro t ht
  refine Subtype.ext <| funext fun j ↦ ((forget_sheaf L) D hd).isSeparatedFor.ext ?_
  intro V f hf
  exact (congrArg (fun w : RankFrame L p n V ↦ w.val j) (ht f hf)).trans (h j f hf).symm

end ScottishEighteen.Affinoid.Site
end
