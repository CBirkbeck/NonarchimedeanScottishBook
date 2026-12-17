module

public import LocalPerfectoid.Questions.Q11.OpenEmbedding
public import Mathlib.Algebra.Category.Ring.Basic

/-! # Compatible ring sections on the pasted G-space -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Pasting
open CategoryTheory Opposite Set TauCeti TauCeti.GTopology TauCeti.GTopology.PastedOpens

universe u v w s
variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {I : Type w} (G : GTopology ι) (U : I → B) (P : Bᵒᵖ ⥤ CommRingCat.{s})

abbrev res {Z V : B} (h : Z ≤ V) := (P.map (homOfLE h).op).hom

omit [OrderTop B] in
theorem res_res {Z W V : B} (h : Z ≤ W) (k : W ≤ V) (x : P.obj (op V)) :
    res P h (res P k x) = res P (h.trans k) x := by
  change ((P.map (homOfLE k).op ≫ P.map (homOfLE h).op).hom) x = _
  rw [← P.map_comp]
  rfl

omit [OrderTop B] in
theorem res_self {V : B} (x : P.obj (op V)) : res P le_rfl x = x := by
  change (P.map (𝟙 (op V))).hom x = x
  rw [P.map_id]
  rfl

/-- Sections on a union are tuples of sections agreeing on every overlap. -/
def matching (W : I → B) : Subring (∀ i, P.obj (op (W i))) where
  carrier := {x | ∀ i j (Z : B) (hi : Z ≤ W i) (hj : Z ≤ W j),
    res P hi (x i) = res P hj (x j)}
  add_mem' := by
    intro x y hx hy i j Z hi hj
    simp only [Pi.add_apply, map_add, hx i j Z hi hj, hy i j Z hi hj]
  zero_mem' := by intro i j Z hi hj; simp
  mul_mem' := by
    intro x y hx hy i j Z hi hj
    simp only [Pi.mul_apply, map_mul, hx i j Z hi hj, hy i j Z hi hj]
  one_mem' := by intro i j Z hi hj; simp
  neg_mem' := by
    intro x hx i j Z hi hj
    simp only [Pi.neg_apply, map_neg, hx i j Z hi hj]

/-- The canonical map to the ring of matching tuples. -/
def comparison {V : B} (W : I → B) (le : ∀ i, W i ≤ V) :
    P.obj (op V) →+* matching P W where
  toFun x := ⟨fun i ↦ res P (le i) x, by intro i j Z hi hj; rw [res_res, res_res]⟩
  map_one' := Subtype.ext (funext fun i ↦ map_one (res P (le i)))
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (res P (le i)))
  map_mul' x y := Subtype.ext (funext fun i ↦ map_mul (res P (le i)) x y)
  map_add' x y := Subtype.ext (funext fun i ↦ map_add (res P (le i)) x y)

variable (hp : Presieve.IsSheaf G.grothendieckTopology (P ⋙ forget CommRingCat))

include hp in
theorem bijective_comparison {V : B} (W : I → B) (le : ∀ i, W i ≤ V)
    (hc : G.Covers V (range W)) : Function.Bijective (comparison P W le) := by
  let π (i : I) : W i ⟶ V := homOfLE (le i)
  have he : coverPresieve V (range W) = Presieve.ofArrows W π := by
    funext Z f
    apply propext
    rw [coverPresieve_apply]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim f (π i)]
      exact Presieve.ofArrows.mk _
    · rintro ⟨i⟩
      exact ⟨i, rfl⟩
  have h := (G.isSheaf_iff _).mp hp V _ hc
  rw [he, Presieve.isSheafFor_arrows_iff] at h
  have H (x : matching P W) : ∃! t, ∀ i, res P (le i) t = x.val i :=
    h x.val (fun i j Z a b _ ↦ x.property i j Z (leOfHom a) (leOfHom b))
  constructor
  · intro x y hxy
    apply (H (comparison P W le x)).unique (fun i ↦ rfl)
    rw [hxy]
    exact fun i ↦ rfl
  · intro x
    obtain ⟨t, ht, _⟩ := H x
    exact ⟨t, Subtype.ext (funext ht)⟩

/-- Ring of sections over any open in the pasted space, including opens
that are not admissible in the ambient space. -/
abbrev sections (W : Opens G U) := matching P (fun i ↦ (toPiece i W).val)

def restrictSections {W V : Opens G U} (h : W ≤ V) : sections G U P V →+* sections G U P W :=
  let r (i : I) := res P (show (toPiece i W).val ≤ (toPiece i V).val from toPiece_mono i h)
  { toFun := fun x ↦ ⟨fun i ↦ r i (x.val i), by
      intro i j Z hi hj
      dsimp only [r]
      rw [res_res, res_res]
      exact x.property i j Z _ _⟩
    map_zero' := Subtype.ext (funext fun i ↦ map_zero (r i))
    map_one' := Subtype.ext (funext fun i ↦ map_one (r i))
    map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (r i) _ _)
    map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (r i) _ _) }

/-- The ring presheaf obtained by gluing the restrictions of P. -/
def pastedRings : (Opens G U)ᵒᵖ ⥤ CommRingCat.{max w s} where
  obj W := CommRingCat.of (sections G U P W.unop)
  map f := CommRingCat.ofHom (restrictSections G U P (leOfHom f.unop))
  map_id W := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (funext fun i ↦ res_self P (x.val i))
  map_comp {V W Z} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (funext fun i ↦ (res_res P
      (show (toPiece i Z.unop).val ≤ (toPiece i W.unop).val from toPiece_mono i (leOfHom g.unop))
      (show (toPiece i W.unop).val ≤ (toPiece i V.unop).val from toPiece_mono i (leOfHom f.unop))
      (x.val i)).symm)

/-- Pullback of sections along the canonical inclusion. -/
def pullSections (V : B) : P.obj (op V) →+* sections G U P (traceOpen G U V) :=
  comparison P _ fun i ↦ (toPiece_trace G U i V).le.trans inf_le_left

theorem pull_natural {V W : B} (h : W ≤ V) (x : P.obj (op V)) :
    restrictSections G U P (W := traceOpen G U W) (V := traceOpen G U V)
      (show traceOpen G U W ≤ traceOpen G U V from preimage_mono (ι.monotone h))
      (pullSections G U P V x) = pullSections G U P W (res P h x) := by
  apply Subtype.ext
  funext i
  change res P _ (res P _ x) = res P _ (res P h x)
  rw [res_res, res_res]

include hp in
/-- On an admissible union the comparison is an isomorphism of rings on
every open of that union. The same map is used in the naturality square. -/
theorem pull_bijective {D V : B} (h : G.Covers D (range U)) (hv : V ≤ D) :
    Function.Bijective (pullSections G U P V) := by
  apply bijective_comparison G P hp
  have hx : (fun i ↦ (toPiece i (traceOpen G U V)).val) = fun i ↦ U i ⊓ V :=
    funext fun i ↦ (toPiece_trace G U i V).trans (inf_comm _ _)
  rw [hx]
  simpa only [← range_comp, Function.comp_def] using G.restriction h V hv

end ScottishEleven.Pasting
end
