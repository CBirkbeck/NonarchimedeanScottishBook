module

public import LocalPerfectoid.Questions.Q11.Paste
public import LocalPerfectoid.Questions.Q11.StrongSite

/-!
# Problem 11 in pasted G-topologies

An open embedding of G-spaces means a continuous map identifying the source
with an admissible open endowed with its induced G-topology. Neither the
criterion nor its definition below uses affinoid test functions.
-/

@[expose] public section
noncomputable section

namespace ScottishEleven.Pasting
open Set TauCeti TauCeti.GTopology TauCeti.GTopology.PastedOpens

universe u v w
variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {I : Type w} (G : GTopology ι) (U : I → B) (hG : G.Saturated)

/-- There is a continuous inverse defined on an admissible open. Since
the original map is injective, the stated right inverse is also a left inverse. -/
def OpenEmbedding {Y : Type*} {D : Type*} [SemilatticeInf D] [OrderTop D]
    {κ : D ↪o Set Y} {H : GTopology κ} {G : GTopology ι} (f : H.ContinuousMap G) : Prop :=
  Function.Injective f ∧ ∃ V : B, (∀ y, f y ∈ ι V) ∧
    ∃ g : (G.restrict V).ContinuousMap H, ∀ x, f (g x) = x.val

theorem image_trace (i : I) (W : Opens G U) :
    ι (toPiece i W).val = (Subtype.val '' (W : Set (Points ι U))) ∩ ι (U i) := by
  rw [← image_emb U i (toPiece i W), coe_toPiece]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, hx, rfl⟩, x.property⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hi⟩
    exact ⟨⟨x, hi⟩, hx, rfl⟩

theorem union_eq {V : B} (h : G.Covers V (range U)) : (⋃ i, ι (U i)) = ι V := by
  rw [← G.union_eq h, ← range_comp, sUnion_range]
  rfl

include hG in
theorem of_cover {V : B} (h : G.Covers V (range U)) :
    OpenEmbedding (inclusion G U hG) := by
  have he := union_eq G U h
  have hx (x : Points ι U) : x.val ∈ ι V := he ▸ x.property
  have hm (W : Opens G U) : ∃ Z : Iic V, ι Z.val = Subtype.val '' (W : Set (Points ι U)) := by
    have hs : Subtype.val '' (W : Set (Points ι U)) ⊆ ι V := by
      rintro _ ⟨x, _, rfl⟩
      exact hx x
    obtain ⟨Z, hZ⟩ := hG.mem_range_of_covers h _ hs (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, image_trace G U i W⟩)
    exact ⟨⟨Z, ι.le_iff_le.mp (hZ.subset.trans hs)⟩, hZ⟩
  choose z hz using hm
  have hi (W : Opens G U) (i : I) : (z W).val ⊓ U i = (toPiece i W).val :=
    ι.injective (by rw [G.map_inf, hz, image_trace])
  let g (x : ι V) : Points ι U := ⟨x.val, he.symm ▸ x.property⟩
  refine ⟨Subtype.val_injective, V, hx, ⟨g, z, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro W
    rw [restrictEmbedding_apply, hz, pastedOpensEmbedding_apply]
    ext x
    exact ⟨fun ⟨y, hy, e⟩ ↦ show g x ∈ W from (show y = g x from Subtype.ext e) ▸ hy,
      fun h' ↦ ⟨g x, h', rfl⟩⟩
  · intro W S hc
    rw [restrict_covers_iff, hG.covers_iff_restriction h (z W).property]
    constructor
    · rintro _ ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      apply ι.le_iff_le.mp
      rw [hz, hz]
      exact image_mono (SetLike.coe_subset_coe.mpr ((glued G U hG).subset hc Z hZ))
    · rintro _ ⟨i, rfl⟩
      rw [hi, image_image, image_image]
      simp only [hi]
      simpa only [image_image] using (glued_covers G U hG).mp hc i

include hG in
theorem cover_of_embedding (h : OpenEmbedding (inclusion G U hG)) :
    ∃ V, G.Covers V (range U) := by
  obtain ⟨_, V, hV, g, hg⟩ := h
  have he (i : I) : (g.comap (traceOpen G U (U i))).val = U i := by
    apply ι.injective
    rw [← image_restrictEmbedding (ι := ι) V, g.coe_comap, pastedOpensEmbedding_apply]
    have hg' (x : ι V) : (g x).val = x.val := hg x
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hg' x]
      exact hx
    · intro x hx
      let y : Points ι U := ⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩
      let z : ι V := ⟨x, hV y⟩
      refine ⟨z, ?_, rfl⟩
      change (g z).val ∈ ι (U i)
      rw [hg']
      exact hx
  have hc := g.covers_comap (charts_cover G U hG)
  rw [g.comap_top, restrict_covers_iff, image_image, ← range_comp] at hc
  refine ⟨V, ?_⟩
  convert hc using 1
  exact congrArg range (funext fun i ↦ (he i).symm)

theorem embedding_iff :
    OpenEmbedding (inclusion G U hG) ↔ ∃ V, G.Covers V (range U) :=
  ⟨cover_of_embedding G U hG, fun ⟨_, h⟩ ↦ of_cover G U hG h⟩

end ScottishEleven.Pasting

namespace ScottishEleven
open TauCeti Pasting

universe u
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ}

def gluedInclusion (C : ℕ → Chart K d) :=
  letI : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩
  inclusion StrongAdmissibleOpen.strongGTopology (fun i ↦ (C i).domain.toStrongAdmissibleOpen)
    StrongAdmissibleOpen.saturated_strongGTopology

theorem openImmersion_iff_embedding (C : ℕ → Chart K d) :
    IsOpenImmersion C ↔ OpenEmbedding (gluedInclusion C) := by
  let : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩
  rw [isOpenImmersion_iff_strongCover]
  exact (embedding_iff StrongAdmissibleOpen.strongGTopology
    (fun i ↦ (C i).domain.toStrongAdmissibleOpen)
    StrongAdmissibleOpen.saturated_strongGTopology).symm

/-- The actual map of pasted classical G-topologies is an open embedding
before extending the field. After extension no continuous inverse from
an admissible open exists. -/
theorem problem11_paste :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ OpenEmbedding (gluedInclusion C) ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ (C n).baseChange L) ∧
      ¬ OpenEmbedding (gluedInclusion (fun n ↦ (C n).baseChange L)) := by
  obtain ⟨K, _, _, _, L, _, _, _, _, C, hK, hC, ho, hb, hL, hs, hn⟩ := problem11
  exact ⟨K, inferInstance, inferInstance, inferInstance, L, inferInstance, inferInstance,
    inferInstance, inferInstance, C, hK, hC, (openImmersion_iff_embedding C).mp ho,
    hb, hL, hs, fun h ↦ hn ((openImmersion_iff_embedding _).mpr h)⟩

end ScottishEleven
end
