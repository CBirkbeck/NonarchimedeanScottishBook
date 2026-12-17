module

public import LocalPerfectoid.Questions.Q18.Join

/-! # Gluing finite étale models over one Laurent cut -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory

variable {A B C D E : Chart} {Y : PreAdicSpace.{0}} {f : Y ⟶ A.X}
    {U V W : Set A.Val} {t : Hom A B} {l : Hom B C} {r : Hom B D}
    {p : Hom C E} {q : Hom D E}

/-- Finite étale affinoid presentation is local on the base for one Laurent
cut. The gluing takes place in the category of pre-adic spaces, with the
full preimage of the target chart as its range. -/
theorem step [IsStablyUniform B.R] [IsStablyUniform C.R] [IsStablyUniform D.R]
    (hY : isSheafy Y) (ht : Open t U) (hV : V ∈ spaRationalFamily A.pair.plus)
    (hW : W ∈ spaRationalFamily A.pair.plus) (h : V ∪ W = U)
    (H : Square l r p q (t.spaComap ⁻¹' V) (t.spaComap ⁻¹' W))
    (hv : HasModel f V) (hw : HasModel f W) : Nonempty (Model f t) := by
  have hrV := t.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hV
  have hrW := t.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hW
  have hl := ht.comp (open_of_represents (f := l) H.left hrV) (Set.subset_union_left.trans h.le)
  have hr := ht.comp (open_of_represents (f := r) H.right hrW) (Set.subset_union_right.trans h.le)
  obtain ⟨M⟩ := hv C _ hl
  obtain ⟨N⟩ := hw D _ hr
  obtain ⟨Z, u, v, hu, hv', hMN⟩ := M.common N hl hr hW
  rw [← Pair.Hom.comp_assoc, Pair.Hom.spaComap_comp] at hu hv'
  have hu' : Open u ((M.x.comp l).spaComap ⁻¹' (t.spaComap ⁻¹' W)) := hu
  have hv'' : Open v ((N.x.comp r).spaComap ⁻¹' (t.spaComap ⁻¹' V)) := hv'
  obtain ⟨J, a, b, c, ha, hb, hc, hb', hc', hbc⟩ :=
    join H hrV hrW M.et N.et hu' hv'' (M.compatible N ht hMN.comm)
  have hJ := intersection hc' (show Open u ((b.comp a).spaComap ⁻¹' (t.spaComap ⁻¹' W)) from
    hb ▸ hu') hbc
  have hcov : t.spaComap ⁻¹' V ∪ t.spaComap ⁻¹' W = Set.univ := by
    rw [← Set.preimage_union, h]
    exact Set.eq_univ_of_forall ht.images
  have hj := covers hb' hc' hcov
  have := M.imm
  have := N.imm
  have := hu.immersion
  have := hb'.immersion
  have := hc'.immersion
  obtain ⟨i, hi, hi₁, hi₂, him⟩ := hJ.open_map J.sheafy hY hMN hj
  refine ⟨⟨J, a, ha, i, hi, ?_, ?_⟩⟩
  · rw [him, M.image, N.image, hl.image, hr.image, ht.image, ← Set.preimage_union,
      ← Set.preimage_union, h]
  · apply binary_ext J.sheafy hj
    · rw [← Category.assoc, hi₁, M.comm, map_comp, ← Category.assoc, ← map_comp, hb, map_comp,
        Category.assoc]
    · rw [← Category.assoc, hi₂, N.comm, map_comp, ← Category.assoc, ← map_comp, hc, map_comp,
        Category.assoc]

end ScottishEighteen.Patch.Chart
end
