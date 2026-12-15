module

public import LocalPerfectoid.Questions.Q30.Difference
public import LocalPerfectoid.Questions.Q30.Subdivision
public import LocalPerfectoid.Questions.Q30.Separate
public import LocalPerfectoid.Questions.Q30.PieceNoeth
public import LocalPerfectoid.Questions.Q30.Locus

/-!
# Noetherianity of the constrained Laurent annulus

For each principal generator with nonzero scalar component, use a new
subdivision, avoiding its finitely many exceptional radii. Its quotient
vanishes near every irrational point and splits at every chosen cut.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus

open Graph Radii TauCeti TauCeti.Huber

variable {F : Type} [Field F] {L T l r u v : ℝ}

theorem restrict_twice (hl : L ≤ l) (hlr : l ≤ r) (hr : r ≤ T)
    (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hb : u < b)
    (x : piece F (hl.trans (hlr.trans hr)) ((hl.trans hu).trans_lt hb)) :
    restrict hu huv hv hb (restrict hl hlr hr (hu.trans_lt hb) x) =
      restrict (hl.trans hu) huv (hv.trans hr) hb x := by
  apply Subtype.ext
  apply Ambient.ext
  intro J
  exact res_res hl hlr hr hu huv hv (Ambient.coeff x.val J)

theorem restrict_self (h : l ≤ r) (hb : l < b) (x : piece F h hb) :
    restrict le_rfl h le_rfl hb x = x := by
  apply Subtype.ext
  apply Ambient.ext
  intro J
  exact res_self h (Ambient.coeff x.val J)

theorem section_char (l r : ℝ) (p : ℕ) [CharP F p] : CharP (SectionRing F l r) p := by
  have : Nontrivial (SectionRing F l r) := NormOneClass.nontrivial
  exact charP_of_injective_ringHom (c (k := Residue F) l r).injective p

theorem ordinary_noeth (hl : ¬Irrational l) (hr : ¬Irrational r) (h : l ≤ r) :
    IsNoetherianRing (R F l r) := by
  obtain ⟨q,rfl⟩ := not_not.mp hl
  obtain ⟨q',rfl⟩ := not_not.mp hr
  exact noetherian_ordinary F q q' (by exact_mod_cast h)

variable (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]

include p in
theorem piece_noetherian (ha : a ≤ L) (h : L < T) (hb : T ≤ b)
    (hL : ¬Irrational L) (hT : ¬Irrational T ∨ T = b) :
    IsNoetherianRing ↥(piece F h.le (h.trans_le hb)) := by
  apply Interval.noetherian_of_principal
  intro g hg
  let P {l r : ℝ} (hl : L ≤ l) (hlr : l < r) (hr : r ≤ T) :=
    IsNoetherianRing (↥(piece F hlr.le (hlr.trans_le (hr.trans hb))) ⧸
      Ideal.span {restrict hl hlr.le hr (hlr.trans_le (hr.trans hb)) g})
  suffices P le_rfl h le_rfl by
    unfold P at this
    rwa [restrict_self] at this
  apply patch_intervals h hb hL hT @P (finite_nonunits hg)
  · intro l r hl hlr hr il ir hs
    have := ordinary_noeth (F := Residue F) il ir hlr.le
    have := noetherian_piece (scalar_dense (F := F) p) (ha.trans hl) hlr.le (hr.trans hb)
      (hlr.trans_le (hr.trans hb)) hs
    unfold P
    infer_instance
  · intro t ht ht' hi
    obtain ⟨d,e,ht'',hu⟩ := unit_near_irrational ht ht' hi hg
    refine ⟨d,e,ht'',?_⟩
    intro l r hl hlr hr _ _ hs
    have := section_char (F := F) l r p
    have he := Interval.isUnit_of_coeff p
      (restrict hl hlr.le hr (hlr.trans_le (hr.trans hb)) g) (hu hl hlr.le hr hs)
    unfold P
    rw [Patching.noetherian_quotient_iff]
    intro I hI
    rw [I.eq_top_of_isUnit_mem hI he]
    exact Module.Finite.fg_top
  · intro l r q hl hu hv hr hq left right
    have := section_char (F := F) q q p
    apply (rational_cut (F := F) p (ha.trans hl) (hr.trans hb) q hu hv).noetherian_of_unit
    · rw [restrict_twice,restrict_twice]
      apply Interval.isUnit_of_coeff p
      change IsUnit (res (hl.trans hu.le) le_rfl (hv.le.trans hr) (Ambient.coeff g.val ∅))
      rw [← ev_self (res (hl.trans hu.le) le_rfl (hv.le.trans hr) (Ambient.coeff g.val ∅)), ev_res]
      exact of_not_not (fun hn ↦ hq ⟨hl.trans hu.le,hv.le.trans hr,hn⟩)
    · rw [restrict_twice]
      exact left
    · rw [restrict_twice]
      exact right

include p in
theorem noetherian : IsNoetherianRing (A F) := by
  have hn := piece_noetherian (F := F) p le_rfl ((a_lt_s 0).trans (s_lt_b 0))
    le_rfl (fun h ↦ h ⟨1,by simp [a]⟩) (.inr rfl)
  rw [global_piece] at hn
  let e := (Interval.globalEquiv (tests F)).symm
  exact isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective

open TauCeti.ValuationSpectrum
attribute [local instance] atB

/-- In each prime characteristic the same complete noetherian Tate domain
has a nonnoetherian stalk. The unrestricted strong noetherianity assertion
requires control of positive numbers of Tate variables. -/
theorem noetherian_example (p : ℕ) [Fact p.Prime] :
    let B := A (ZMod p)
    CompleteSpace B ∧ IsTateRing B ∧ IsDomain B ∧ IsNoetherianRing B ∧ CharP B p ∧
    ¬IsUniform B ∧ Function.Injective (inputs (ZMod p)).coordinates.ρ ∧
    ∃ x : spa (powerBoundedSubring B), ∀ P : PairOfDefinition B,
      ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P (powerBoundedSubring B)).stalk x) := by
  obtain ⟨hc,ht,hd,he⟩ := example_at_prime p
  exact ⟨hc,ht,hd,noetherian p,he⟩

end ScottishThirty.Annulus
end
