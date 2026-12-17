module

public import LocalPerfectoid.Questions.Q30.Specialization
public import LocalPerfectoid.Questions.Q30.Noetherian
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Krull dimension one for the constrained Laurent annulus

Every nonzero principal quotient is Artinian. Subdivide away from the
finitely many nonunit radii, so these quotients split as products at the
cuts. The quotients vanish near irrational radii and are Artinian on the
ordinary rational pieces by the dimension bound for Laurent series.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty

/-- The primes left after killing a generator must all be maximal. -/
theorem artinian_mod_iff {B : Type} [CommRing B] [IsNoetherianRing B] (x : B) :
    IsArtinianRing (B ⧸ Ideal.span {x}) ↔
      ∀ I : Ideal B, I.IsPrime → x ∈ I → I.IsMaximal := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  let f := Ideal.Quotient.mk (Ideal.span {x})
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  constructor
  · intro h I hi hx
    have hk : RingHom.ker f ≤ I := by
      rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hx
    have := h (I.map f) (Ideal.map_isPrime_of_surjective hf hk)
    have hm := Ideal.comap_isMaximal_of_surjective f hf (K := I.map f)
    rwa [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk] at hm
  · intro h I hi
    have := h (I.comap f) (hi.comap f) (show f x ∈ I by
      rw [show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))]; exact I.zero_mem)
    have hk : RingHom.ker f ≤ I.comap f := fun y hy ↦
      show f y ∈ I from (RingHom.mem_ker.mp hy).symm ▸ I.zero_mem
    have hm := Ideal.IsMaximal.map_of_surjective_of_ker_le hf hk
    rwa [Ideal.map_comap_of_surjective f hf] at hm

namespace Graph.Interval
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    {G : Tests R} {F : Finset ℕ}

/-- In characteristic p the kernel of the empty-coordinate map consists
of p-nilpotent elements. Every prime contains it, so maximality can be
checked in the ordinary ring whenever the map is surjective. -/
theorem artinian_mod_of_dimension [NoZeroDivisors R] [Ring.KrullDimLE 1 R]
    [IsNoetherianRing ↥(ring G F)] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hs : Function.Surjective (emptyCoeff G F)) (x : ring G F)
    (hx : Ambient.coeff x.val ∅ ≠ 0) :
    IsArtinianRing (↥(ring G F) ⧸ Ideal.span {x}) := by
  rw [artinian_mod_iff]
  intro I hi h
  let f := emptyCoeff G F
  have hk : RingHom.ker f ≤ I := by
    intro z hz
    have hz' : Ambient.coeff z.val ∅ = 0 := RingHom.mem_ker.mp hz
    apply hi.mem_of_pow_mem p
    have he : z ^ p = 0 := by
      apply Subtype.ext
      apply Ambient.ext
      intro s
      rw [coeff_pow p, hz', zero_pow (Fact.out : p.Prime).ne_zero]
      simp
    rw [he]; exact I.zero_mem
  have hm := Ideal.map_isPrime_of_surjective hs hk
  have : (I.map f).IsMaximal := hm.isMaximal_of_ne_bot (by
    intro e
    have hh := Ideal.mem_map_of_mem f h
    rw [e] at hh
    exact hx hh)
  have he := Ideal.comap_isMaximal_of_surjective f hs (K := I.map f)
  rwa [Ideal.comap_map_of_surjective f hs, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk] at he

end Graph.Interval

namespace Annulus
open Graph Radii

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]

include p in
/-- Cut away from the finitely many nonunit radii. The principal quotient
splits at each cut, vanishes near irrational radii, and on ordinary pieces
is Artinian under the ordinary dimension bound. -/
theorem artinian_piece {L T : ℝ} (ha : a ≤ L) (h : L < T) (hb : T ≤ b)
    (hL : ¬Irrational L) (hT : ¬Irrational T ∨ T = b)
    (g : piece F h.le (h.trans_le hb)) (hg : Ambient.coeff g.val ∅ ≠ 0) :
    IsArtinianRing (↥(piece F h.le (h.trans_le hb)) ⧸ Ideal.span {g}) := by
  let P {l r : ℝ} (hl : L ≤ l) (hlr : l < r) (hr : r ≤ T) :=
    IsArtinianRing (↥(piece F hlr.le (hlr.trans_le (hr.trans hb))) ⧸
      Ideal.span {restrict hl hlr.le hr (hlr.trans_le (hr.trans hb)) g})
  suffices P le_rfl h le_rfl by
    unfold P at this
    rwa [restrict_self] at this
  apply patch_intervals h hb hL hT @P (finite_nonunits hg)
  · intro l r hl hlr hr il ir hs
    have := piece_noetherian (F := F) p (ha.trans hl) hlr (hr.trans hb) il (.inl ir)
    have : Ring.KrullDimLE 1 (SectionRing F l r) := by
      obtain ⟨q, rfl⟩ := not_not.mp il
      obtain ⟨q', rfl⟩ := not_not.mp ir
      exact ordinary_dimension _ q q' (Rat.cast_le.mp hlr.le)
    have := section_char (F := F) l r p
    have := ordinary_domain (Residue F) hlr.le
    apply Interval.artinian_mod_of_dimension p
    · intro z
      obtain ⟨y, hy⟩ := (muted_ordinary (scalar_dense (F := F) p) (ha.trans hl) hlr.le
        (hr.trans hb) (hlr.trans_le (hr.trans hb)) hs).2.2 z
      exact ⟨Interval.embed _ _ y, hy⟩
    exact (map_ne_zero_iff _ (res_inj hl hlr.le hr)).mpr hg
  · intro t ht ht' hi
    obtain ⟨d, e, ht'', hu⟩ := unit_near_irrational ht ht' hi hg
    refine ⟨d, e, ht'', ?_⟩
    intro l r hl hlr hr il ir hs
    have := piece_noetherian (F := F) p (ha.trans hl) hlr (hr.trans hb) il ir
    have := section_char (F := F) l r p
    have he := Interval.isUnit_of_coeff p
      (restrict hl hlr.le hr (hlr.trans_le (hr.trans hb)) g) (hu hl hlr.le hr hs)
    unfold P
    rw [artinian_mod_iff]
    exact fun I hi hI ↦ (hi.ne_top (I.eq_top_of_isUnit_mem hI he)).elim
  · intro l r q hl hu hv hr hq left right
    have := section_char (F := F) q q p
    let g' := restrict hl (hu.trans hv).le hr ((hu.trans hv).trans_le (hr.trans hb)) g
    let H := rational_cut (F := F) p (ha.trans hl) (hr.trans hb) q hu hv
    have hunit : IsUnit (restrict hu.le le_rfl le_rfl (hv.trans_le (hr.trans hb))
        (restrict le_rfl hu.le hv.le ((hu.trans hv).trans_le (hr.trans hb)) g')) := by
      unfold g'
      rw [restrict_twice, restrict_twice]
      apply Interval.isUnit_of_coeff p
      change IsUnit (res (hl.trans hu.le) le_rfl (hv.le.trans hr) (Ambient.coeff g.val ∅))
      rw [← ev_self (res (hl.trans hu.le) le_rfl (hv.le.trans hr) (Ambient.coeff g.val ∅)), ev_res]
      exact of_not_not (fun hn ↦ hq ⟨hl.trans hu.le, hv.le.trans hr, hn⟩)
    refine @RingEquiv.isArtinianRing _ _ _ _ (H.separate g' hunit).symm ?_
    unfold g'
    rw [restrict_twice, restrict_twice]
    unfold P at left right
    infer_instance

include p in
/-- Every nonzero principal quotient of the global annulus is Artinian. -/
theorem artinian_principal (g : A F) (hg : g ≠ 0) :
    IsArtinianRing (A F ⧸ Ideal.span {g}) := by
  have hh := artinian_piece (F := F) p le_rfl ((a_lt_s 0).trans (s_lt_b 0))
    le_rfl (fun h ↦ h ⟨1, by simp [a]⟩) (.inr rfl)
  rw [global_piece] at hh
  let e := Interval.globalEquiv (tests F)
  have hw : Ambient.coeff (e g).val ∅ ≠ 0 :=
    fun h ↦ hg (Graph.scalar_inj (h.trans (map_zero (atSet ∅)).symm))
  have := hh (e g) hw
  let q := Ideal.quotientEquiv (Ideal.span {g}) (Ideal.span {e g}) e
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  exact q.symm.isArtinianRing

include p in
/-- Artinianity extends to every quotient by a nonzero ideal. -/
theorem artinian_quotient (I : Ideal (A F)) (hi : I ≠ ⊥) :
    IsArtinianRing (A F ⧸ I) := by
  obtain ⟨g, hg, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have := artinian_principal p g hne
  exact (Ideal.Quotient.factor_surjective
    ((Ideal.span_singleton_le_iff_mem _).mpr hg)).isArtinianRing

include p in
/-- The global graph domain has Krull dimension exactly one. -/
theorem dimension : ringKrullDim (A F) = 1 := by
  refine le_antisymm ?_ (one_le_dimension F)
  rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
  have := noetherian (F := F) p
  apply Ring.KrullDimLE.mk₁'
  intro I hi hip
  obtain ⟨g, hg, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact (artinian_mod_iff g).mp (artinian_principal p g hne) I hip hg

end Annulus
end ScottishThirty
end
