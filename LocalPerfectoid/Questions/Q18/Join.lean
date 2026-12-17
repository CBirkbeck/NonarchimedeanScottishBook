module

public import LocalPerfectoid.Questions.Q18.Overlap

/-! # Joining finite étale charts over a Laurent cut -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory
open scoped Classical

variable {A B C D K L R Z : Chart} {Y : PreAdicSpace.{0}} {f : Y ⟶ A.X}
    {V W : Set A.Val} {l : Hom A B} {r : Hom A C}

theorem laurent (A : Chart) [IsStablyUniform A.R] (a : A.R) :
    ∃ (B C D : Chart) (_ : IsStablyUniform B.R) (_ : IsStablyUniform C.R)
      (l : Hom A B) (r : Hom A C) (p : Hom B D) (q : Hom C D),
      Square l r p q (Subtype.val ⁻¹' rationalSubset A.pair.plus {a, 1} 1)
        (Subtype.val ⁻¹' rationalSubset A.pair.plus {1} a) := by
  obtain ⟨P, hP, -⟩ := A.sheaf.exists_compatible_isSheaf
  obtain ⟨B, C, D, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, U, W,
    l, r, p, q, H⟩ :=
    laurent_square A.pair P hP a
  exact ⟨⟨B, T, isSheafyForEveryPresentation_of_isStablyUniform T.isRingOfIntegralElements⟩,
    ⟨C, U, isSheafyForEveryPresentation_of_isStablyUniform U.isRingOfIntegralElements⟩,
    ⟨D, W, isSheafyForEveryPresentation_of_isStablyUniform W.isRingOfIntegralElements⟩,
    inferInstanceAs (IsStablyUniform B), inferInstanceAs (IsStablyUniform C), l, r, p, q, H⟩

theorem sheafy (A : Chart) : isSheafy A.X :=
  (AdicSpace.ofPair A.pair A.sheaf).property.isSheafy

theorem join [IsStablyUniform A.R] {p : Hom B D} {q : Hom C D} (H : Square l r p q V W)
    (hV : V ∈ spaRationalFamily A.pair.plus) (hW : W ∈ spaRationalFamily A.pair.plus)
    {x : Hom B L} {y : Hom C R} {u : Hom L Z} {v : Hom R Z}
    (hx : x.IsFiniteEtale) (hy : y.IsFiniteEtale)
    (hu : Open u ((x.comp l).spaComap ⁻¹' W))
    (hv : Open v ((y.comp r).spaComap ⁻¹' V))
    (h : u.comp (x.comp l) = v.comp (y.comp r)) :
    ∃ (J : Chart) (a : Hom A J) (b : Hom J L) (c : Hom J R),
      a.IsFiniteEtale ∧ x.comp l = b.comp a ∧ y.comp r = c.comp a ∧
      Open b (a.spaComap ⁻¹' V) ∧ Open c (a.spaComap ⁻¹' W) ∧ u.comp b = v.comp c := by
  obtain ⟨E, _, _, _, _, _, _, _, _, J, a, b, c, ha, hb, hc, hb', hc', hbc, -⟩ :=
    H.glue hx hy
      (hu.represents ((x.comp l).spaComap_preimage_mem_spaRationalFamily_of_isTateRing hW))
      (hv.represents ((y.comp r).spaComap_preimage_mem_spaRationalFamily_of_isTateRing hV)) h
  let T : Chart :=
    ⟨E, J, isSheafyForEveryPresentation_of_isStablyUniform J.isRingOfIntegralElements⟩
  exact ⟨T, a, b, c, ha, hb.condition, hc.condition,
    open_of_represents (A := T) (B := L) hb'
      (a.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hV),
    open_of_represents (A := T) (B := R) hc'
      (a.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hW), hbc⟩

theorem intersection {x : Hom A K} {y : Hom K L} {z : Hom K R}
    {u : Hom L Z} {v : Hom R Z}
    (hz : Open z (x.spaComap ⁻¹' W))
    (hu : Open u ((y.comp x).spaComap ⁻¹' W)) (h : u.comp y = v.comp z) :
    Overlap (map y) (map z) (map u) (map v) := by
  constructor
  · rw [← map_comp, ← map_comp, h]
  · apply image_of_factor
    rw [hu.image, hz.image]
    ext j
    simp only [Set.mem_preimage, point_map, Pair.Hom.spaComap_comp, Function.comp_apply]

theorem covers {x : Hom A K} {y : Hom K L} {z : Hom K R}
    (hy : Open y (x.spaComap ⁻¹' V)) (hz : Open z (x.spaComap ⁻¹' W))
    (h : V ∪ W = Set.univ) : Set.range (map y).base ∪ Set.range (map z).base = Set.univ := by
  rw [hy.image, hz.image, ← Set.preimage_union, ← Set.preimage_union, h,
    Set.preimage_univ, Set.preimage_univ]

end ScottishEighteen.Patch.Chart
end
