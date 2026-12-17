module

public import TauCeti.Topology.GTopology.Paste
public import TauCeti.Topology.GTopology.Restrict

/-!
# The G-topological space of an arbitrary family of opens

We form the union on points, give each piece its induced G-topology, and
use the BGR pasting construction. The resulting map to the ambient space
is continuous even if its image is not an admissible open.
-/

@[expose] public section
noncomputable section

namespace ScottishEleven.Pasting
open Set TauCeti TauCeti.GTopology TauCeti.GTopology.PastedOpens

universe u v w
variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {I : Type w} (G : GTopology ι) (U : I → B)

abbrev Points (ι : B ↪o Set X) (U : I → B) := ↥(⋃ i, ι (U i))

def part (ι : B ↪o Set X) (U : I → B) (i : I) : Set (Points ι U) :=
  Subtype.val ⁻¹' ι (U i)

omit [OrderTop B] in
theorem union_parts : ⋃ i, part ι U i = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Forget the two subtype witnesses, membership in the union and in a piece. -/
def ambient (ι : B ↪o Set X) (U : I → B) (i : I) (x : part ι U i) : X := x.val.val

omit [OrderTop B] in
theorem inj (i : I) : Function.Injective (ambient ι U i) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

omit [OrderTop B] in
theorem range_ambient (i : I) : range (ambient ι U i) = ι (U i) := by
  refine Subset.antisymm ?_ fun x hx ↦ ⟨⟨⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩, hx⟩, rfl⟩
  rintro _ ⟨x, rfl⟩
  exact x.property

def emb (ι : B ↪o Set X) (U : I → B) (i : I) : Iic (U i) ↪o Set (part ι U i) :=
  .ofMapLEIff (fun V ↦ ambient ι U i ⁻¹' ι V.val) fun V W ↦ by
    constructor
    · intro h
      apply Subtype.coe_le_coe.mp
      apply ι.le_iff_le.mp
      intro x hx
      have hi := ι.monotone V.property hx
      exact h (a := ⟨⟨x, mem_iUnion.mpr ⟨i, hi⟩⟩, hi⟩) hx
    · exact fun h ↦ preimage_mono (ι.monotone h)

omit [OrderTop B] in
theorem image_emb (i : I) (V : Iic (U i)) :
    ambient ι U i '' emb ι U i V = ι V.val := by
  change ambient ι U i '' (ambient ι U i ⁻¹' ι V.val) = _
  rw [image_preimage_eq_inter_range, range_ambient, inter_eq_left.mpr (ι.monotone V.property)]

omit [OrderTop B] in
theorem range_emb (i : I) {V : Set (part ι U i)} :
    V ∈ range (emb ι U i) ↔ ambient ι U i '' V ∈ range ι := by
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨W.val, (image_emb U i W).symm⟩
  · rintro ⟨W, hW⟩
    have hw : W ≤ U i := ι.le_iff_le.mp (by
      rw [hW, ← range_ambient U i]
      exact image_subset_range _ _)
    exact ⟨⟨W, hw⟩, (image_injective.mpr (inj U i)) ((image_emb U i ⟨W, hw⟩).trans hW)⟩

/-- Exactly the topology induced from the ambient space on the indicated
open, with the carrier regarded as a subset of the union. -/
def pieceTopology (i : I) : GTopology (emb ι U i) where
  map_top := eq_univ_of_forall fun x ↦ x.property
  map_inf V W := by
    change ambient ι U i ⁻¹' ι (V.val ⊓ W.val) = _
    rw [G.map_inf, preimage_inter]
    rfl
  Covers := (G.restrict (U i)).Covers
  subset := (G.restrict (U i)).subset
  union_eq {V S} h := by
    change ⋃₀ (emb ι U i '' S) = ambient ι U i ⁻¹' ι V.val
    rw [← G.union_eq ((restrict_covers_iff G).mp h)]
    ext x
    simp [emb, OrderEmbedding.ofMapLEIff]
  identity := (G.restrict (U i)).identity
  restriction := (G.restrict (U i)).restriction
  transitive := (G.restrict (U i)).transitive

theorem piece_covers {i : I} {V : Iic (U i)} {S : Set (Iic (U i))} :
    (pieceTopology G U i).Covers V S ↔ G.Covers V.val (Subtype.val '' S) :=
  restrict_covers_iff G

variable (hG : G.Saturated)

include hG in
theorem piece_saturated (i : I) : (pieceTopology G U i).Saturated where
  empty_mem_range := (range_emb U i).mpr (by rw [image_empty]; exact hG.empty_mem_range)
  mem_range_of_covers {V S} h W hW hc := by
    apply (range_emb U i).mpr
    apply hG.mem_range_of_covers ((piece_covers G U).mp h)
    · exact (image_mono hW).trans (image_emb U i V).subset
    · rintro _ ⟨Z, hZ, rfl⟩
      rw [← image_emb U i Z, ← image_inter (inj U i)]
      exact (range_emb U i).mp (hc Z hZ)
  covers_of_refinement {V S R} hS hR href := by
    rw [piece_covers] at hR ⊢
    apply hG.covers_of_refinement (R := Subtype.val '' R) _ hR
    · rintro _ ⟨Z, hZ, rfl⟩
      obtain ⟨W, hW, hw⟩ := href Z hZ
      exact ⟨W.val, ⟨W, hW, rfl⟩, hw⟩
    · have he := congrArg (fun T ↦ ambient ι U i '' T) hS
      simpa only [image_sUnion, image_image, image_emb] using he

abbrev Opens := PastedOpens (pieceTopology G U)

def glued := paste (pieceTopology G U) (union_parts U) (piece_saturated G U hG)

theorem glued_covers {V : Opens G U} {S : Set (Opens G U)} :
    (glued G U hG).Covers V S ↔
    ∀ i, G.Covers (toPiece i V).val (Subtype.val '' (toPiece i '' S)) := by
  simp only [glued, paste_covers_iff, piece_covers]

/-- Inverse image of any ambient open in the glued space. -/
def traceOpen (V : B) : Opens G U :=
  ⟨Subtype.val ⁻¹' ι V, fun i ↦ by
    refine ⟨⟨V ⊓ U i, inf_le_right⟩, ?_⟩
    ext x
    change ambient ι U i x ∈ ι (V ⊓ U i) ↔ ambient ι U i x ∈ ι V
    rw [G.map_inf]
    exact and_iff_left x.property⟩

theorem toPiece_trace (i : I) (V : B) :
    (toPiece i (traceOpen G U V)).val = V ⊓ U i := by
  have he : toPiece i (traceOpen G U V) = ⟨V ⊓ U i, inf_le_right⟩ := by
    rw [toPiece_eq_iff]
    ext x
    change ambient ι U i x ∈ ι (V ⊓ U i) ↔ ambient ι U i x ∈ ι V
    rw [G.map_inf]
    exact and_iff_left x.property
  exact congrArg Subtype.val he

def inclusion : (glued G U hG).ContinuousMap G where
  toFun := Subtype.val
  comap := traceOpen G U
  coe_comap' _ := by rw [pastedOpensEmbedding_apply]; rfl
  covers_comap {V S} h := by
    rw [glued_covers]
    intro i
    change G.Covers (toPiece i (traceOpen G U V)).val
      (Subtype.val '' (toPiece i '' (traceOpen G U '' S)))
    rw [toPiece_trace, image_image, image_image]
    simp only [toPiece_trace]
    have hr := G.restriction h (V ⊓ U i) inf_le_left
    convert hr using 1
    apply image_congr
    intro W hW
    rw [← inf_assoc, inf_eq_left.mpr (G.subset h W hW)]

/-- The atlas is always admissible in the source. -/
theorem charts_cover : (glued G U hG).Covers ⊤ (range fun i ↦ traceOpen G U (U i)) := by
  rw [glued_covers]
  intro i
  change G.Covers (toPiece i (⊤ : Opens G U)).val
    (Subtype.val '' (toPiece i '' (range fun j ↦ traceOpen G U (U j))))
  rw [toPiece_top, image_image]
  apply hG.covers_of_superset (G.identity (U i))
  · exact singleton_subset_iff.mpr ⟨_, ⟨i, rfl⟩, (toPiece_trace G U i (U i)).trans (inf_idem _)⟩
  · rintro _ ⟨W, _, rfl⟩
    exact (toPiece i W).property

end ScottishEleven.Pasting
end
