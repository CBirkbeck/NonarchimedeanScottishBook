module

public import LocalPerfectoid.Questions.Q11.Sections

/-! # The glued ring presheaf is a sheaf, even when the atlas is not an open immersion -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Pasting
open CategoryTheory Opposite Set TauCeti TauCeti.GTopology TauCeti.GTopology.PastedOpens

universe u v w s
variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {I : Type w} (G : GTopology ι) (U : I → B) (hG : G.Saturated) (P : Bᵒᵖ ⥤ CommRingCat.{s})
  (hp : Presieve.IsSheaf G.grothendieckTopology (P ⋙ forget CommRingCat))

private abbrev patch (i : I) (W : Opens G U) := (toPiece i W).val

private theorem overlap_le (i j : I) {W V : Opens G U} :
    patch G U i V ⊓ patch G U j W ≤ patch G U j V := by
  apply ι.le_iff_le.mp
  unfold patch
  rw [G.map_inf, image_trace, image_trace, image_trace]
  exact fun _ h ↦ ⟨h.1.1, h.2.2⟩

variable {W : Opens G U} {S : Set (Opens G U)}
  (hc : (glued G U hG).Covers W S)

include hc in
private theorem patch_cover (i : I) :
    G.Covers (patch G U i W) (range fun V : S ↦ patch G U i V.val) := by
  have h := (glued_covers G U hG).mp hc i
  rw [image_image] at h
  simpa only [patch, Set.image_eq_range] using h

include hc hp in
private theorem glue_patches (x : ∀ V : S, sections G U P V.val)
    (hx : ∀ (V Z : S), restrictSections G U P (inf_le_left : V.val ⊓ Z.val ≤ V.val) (x V) =
      restrictSections G U P (inf_le_right : V.val ⊓ Z.val ≤ Z.val) (x Z)) :
    ∃! y : sections G U P W,
      ∀ V : S, restrictSections G U P ((glued G U hG).subset hc _ V.property) y = x V := by
  let L (V : S) := (glued G U hG).subset hc _ V.property
  let L' (i : I) (V : S) : patch G U i V.val ≤ patch G U i W := toPiece_mono i (L V)
  have hi (i : I) : ∃! y : P.obj (op (patch G U i W)),
      ∀ V : S, res P (L' i V) y = (x V).val i := by
    have hm : (fun V : S ↦ (x V).val i) ∈ matching P (fun V : S ↦ patch G U i V.val) := by
      intro V Z D hV hZ
      have hd : D ≤ patch G U i (V.val ⊓ Z.val) := by
        rw [patch, toPiece_inf, Iic.coe_inf]
        exact le_inf hV hZ
      have eq := congrArg (fun a : sections G U P (V.val ⊓ Z.val) ↦ res P hd (a.val i)) (hx V Z)
      dsimp only [restrictSections, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at eq
      rw [res_res, res_res] at eq
      exact eq
    have hb := bijective_comparison G P hp _ (L' i) (patch_cover G U hG hc i)
    obtain ⟨y, hy⟩ := hb.surjective ⟨_, hm⟩
    refine ⟨y, fun V ↦ congrFun (congrArg Subtype.val hy) V, ?_⟩
    intro z hz
    exact hb.injective ((show comparison P _ (L' i) z = ⟨_, hm⟩ from
      Subtype.ext (funext hz)).trans hy.symm)
  choose y hy hu using fun i ↦ show ∃ y, (∀ V : S, res P (L' i V) y = (x V).val i) ∧
    ∀ z, (∀ V : S, res P (L' i V) z = (x V).val i) → z = y from hi i
  have hm : y ∈ sections G U P W := by
    intro i j D di dj
    let A (V : S) := patch G U i V.val ⊓ D
    have ha : G.Covers D (range A) := by
      simpa only [← range_comp, Function.comp_def, A] using G.restriction
        (patch_cover G U hG hc i) D di
    apply (bijective_comparison G P hp A (fun _ ↦ inf_le_right) ha).injective
    apply Subtype.ext
    funext V
    have h₁ : A V ≤ patch G U i V.val := inf_le_left
    have h₂ : A V ≤ patch G U j V.val := (inf_le_inf_left _ dj).trans (overlap_le G U i j)
    have e := (x V).property i j (A V) h₁ h₂
    rw [← hy i V, ← hy j V, res_res, res_res] at e
    change res P (show A V ≤ D from inf_le_right) (res P di (y i)) =
      res P (show A V ≤ D from inf_le_right) (res P dj (y j))
    rw [res_res, res_res]
    exact e
  refine ⟨⟨y, hm⟩, fun V ↦ Subtype.ext (funext fun i ↦ hy i V), ?_⟩
  intro z hz
  exact Subtype.ext (funext fun i ↦ hu i (z.val i)
    (fun V ↦ congrFun (congrArg Subtype.val (hz V)) i))

include hp in
/-- Sheaf condition on the actual pasted G-topology. -/
theorem pasted_isSheaf :
    Presieve.IsSheaf (glued G U hG).grothendieckTopology
      (pastedRings G U P ⋙ forget CommRingCat) := by
  rw [(glued G U hG).isSheaf_iff]
  intro W S hc
  let π (V : S) : V.val ⟶ W := homOfLE ((glued G U hG).subset hc _ V.property)
  have he : coverPresieve W S = Presieve.ofArrows (fun V : S ↦ V.val) π := by
    funext Z f
    apply propext
    rw [coverPresieve_apply]
    constructor
    · intro hz
      rw [Subsingleton.elim f (π ⟨Z, hz⟩)]
      exact Presieve.ofArrows.mk _
    · rintro ⟨V⟩
      exact V.property
  rw [he, Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact glue_patches G U hG P hp hc x (fun V Z ↦ hx V Z (V.val ⊓ Z.val)
    (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _))

/-- Each pasted open contained in one chart is the inverse image of an
ambient admissible open contained in that chart. -/
theorem local_open {i : I} (h : W ≤ traceOpen G U (U i)) :
    ∃ V ≤ U i, W = traceOpen G U V := by
  refine ⟨_, (toPiece i W).property, ?_⟩
  apply PastedOpens.ext
  intro x
  change x ∈ W ↔ x.val ∈ ι (toPiece i W).val
  rw [image_trace]
  exact ⟨fun hx ↦ ⟨⟨x, hx, rfl⟩, h hx⟩, fun ⟨⟨y, hy, he⟩, _⟩ ↦
    (show y = x from Subtype.ext he) ▸ hy⟩

include hp hG in
/-- The canonical pullback is an isomorphism on each chart and all of
its opens, regardless of whether the union is admissible. -/
theorem local_bijective {i : I} {V : B} (h : V ≤ U i) :
    Function.Bijective (pullSections G U P V) := by
  apply bijective_comparison G P hp
  apply hG.covers_of_superset (G.identity V)
  · exact singleton_subset_iff.mpr ⟨i, (toPiece_trace G U i V).trans (inf_eq_left.mpr h)⟩
  · rintro _ ⟨j, rfl⟩
    exact (toPiece_trace G U j V).le.trans inf_le_left

include hp in
/-- For any ambient ring sheaf, an open embedding identifies *all* ring
sections on its image with the glued ring sections. The statement applies
in particular to a structure sheaf, without any reducedness assumption. -/
theorem ringed_embedding_iff :
    OpenEmbedding (inclusion G U hG) ↔
      Presieve.IsSheaf (glued G U hG).grothendieckTopology
        (pastedRings G U P ⋙ forget CommRingCat) ∧
      ∃ V : B, G.Covers V (range U) ∧
        ∀ W ≤ V, Function.Bijective (pullSections G U P W) := by
  rw [embedding_iff]
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨pasted_isSheaf G U hG P hp, V, hV, fun _ hw ↦ pull_bijective G U P hp hV hw⟩
  · rintro ⟨_, V, hV, _⟩
    exact ⟨V, hV⟩

end ScottishEleven.Pasting
end
