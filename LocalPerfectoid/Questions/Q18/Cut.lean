module

public import LocalPerfectoid.Questions.Q18.Step
public import LocalPerfectoid.Questions.Q18.Leaf

/-! # The Laurent induction step for finite étale models -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory ScottishNine.LaurentTree
open scoped Classical

variable {A B : Chart} {Y : PreAdicSpace.{0}} {f : Y ⟶ A.X}
    {P : PairOfDefinition A.R} {p : P.Presentation} {c : A.Rˣ} {b : A.R}
    {t : Hom A B}

theorem pull_branch (ht : Open t (domain A.pair.plus p)) (h : Lower A.pair.plus p c b)
    (a : A.R) :
    ∃ z : B.R,
      t.spaComap ⁻¹' domain A.pair.plus (branch p c a b) =
        Subtype.val ⁻¹' rationalSubset B.pair.plus {z, 1} 1 ∧
      t.spaComap ⁻¹' domain A.pair.plus (branch p c b a) =
        Subtype.val ⁻¹' rationalSubset B.pair.plus {1} z := by
  have hb : IsUnit (t.toRingHom b) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp B.pair.plus B.pair.isRingOfIntegralElements _).mpr
    intro v hv
    let x := t.spaComap ⟨v, hv⟩
    have hx : 0 < x.val.valuation b :=
      (pos_iff_ne_zero.mpr (c.isUnit.map x.val.valuation).ne_zero).trans_le (h x (ht.images _))
    have hn : b ∉ x.val.supp := (mem_supp_iff_valuation_eq_zero ..).not.mpr hx.ne'
    unfold x at hn
    rw [Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at hn
    exact hn
  let u := hb.unit
  let z := ↑u⁻¹ * t.toRingHom a
  obtain ⟨hl, hr⟩ := opens_branch A.pair.plus h a
  have he (F : Finset A.R) (s : A.R) :
      t.spaComap ⁻¹' ((opens A.pair.plus p ⊓ spaBasicOpen A.pair.plus F s) : Set A.Val) =
        Subtype.val ⁻¹' rationalSubset B.pair.plus (F.image t.toRingHom) (t.toRingHom s) := by
    rw [← t.spaComap_preimage_rationalSubset]
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, mem_spaBasicOpen]
    exact and_iff_right (ht.images y)
  have hd (p : P.Presentation) :
      domain A.pair.plus p = (opens A.pair.plus p : Set A.Val) :=
    Set.ext fun x ↦ (mem_opens A.pair.plus x p).symm
  refine ⟨z, ?_, ?_⟩
  · rw [hd, hl, TopologicalSpace.Opens.coe_inf, he, Finset.image_insert, Finset.image_singleton]
    have e : laurentCoverOpen B.pair.plus z true =
        spaBasicOpen B.pair.plus {t.toRingHom a, t.toRingHom b} (t.toRingHom b) :=
      laurentCoverOpen_inv_mul_true _ u _
    ext y
    rw [show y ∈ (Subtype.val ⁻¹' rationalSubset B.pair.plus
        {t.toRingHom a, t.toRingHom b} (t.toRingHom b) : Set B.Val) ↔
        y ∈ spaBasicOpen B.pair.plus {t.toRingHom a, t.toRingHom b} (t.toRingHom b) from
          mem_spaBasicOpen.symm, ← e]
    exact mem_spaBasicOpen
  · rw [hd, hr, TopologicalSpace.Opens.coe_inf, he, Finset.image_singleton]
    have e : laurentCoverOpen B.pair.plus z false =
        spaBasicOpen B.pair.plus {t.toRingHom b} (t.toRingHom a) :=
      laurentCoverOpen_inv_mul_false _ u _
    ext y
    rw [show y ∈ (Subtype.val ⁻¹' rationalSubset B.pair.plus {t.toRingHom b} (t.toRingHom a) :
        Set B.Val) ↔ y ∈ spaBasicOpen B.pair.plus {t.toRingHom b} (t.toRingHom a) from
          mem_spaBasicOpen.symm, ← e]
    exact mem_spaBasicOpen

theorem rat_domain (hp : Admissible p) :
    domain A.pair.plus p ∈ spaRationalFamily A.pair.plus :=
  mem_spaRationalFamily_iff.mpr ⟨_, _, hp, rfl⟩

theorem cuts (hY : isSheafy Y) (f : Y ⟶ A.X) (P : PairOfDefinition A.R) :
    Cuts A.pair.plus (fun p : P.Presentation ↦ HasModel f (domain A.pair.plus p)) := by
  intro p c a b hp _ h hl hr _ B _ t ht
  obtain ⟨z, hz, hz'⟩ := pull_branch ht h a
  obtain ⟨C, D, E, _, _, l, r, p', q, H⟩ := Chart.laurent B z
  rw [← hz, ← hz'] at H
  refine step hY ht (rat_domain (admissible_branch hp ..)) (rat_domain (admissible_branch hp ..))
    ?_ H hl hr
  obtain ⟨h₁, h₂, -⟩ := domains A.pair.plus h a
  rw [h₁, h₂]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left, le_total, and_true]

end ScottishEighteen.Patch.Chart
end
