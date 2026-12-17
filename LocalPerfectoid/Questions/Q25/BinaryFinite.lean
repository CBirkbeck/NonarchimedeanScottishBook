module
public import LocalPerfectoid.Questions.Q25.GluePreimage
public import LocalPerfectoid.Questions.Q25.AffineComparison
public import LocalPerfectoid.Questions.Q25.AssembleFinite

/-! # Finite morphisms over a union of two rational affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

namespace Binary
open AffineOpen

variable {X Y Z W U V A B C D : PreAdicSpace.{0}}

variable (h : X ⟶ Y) (a b c d : AffineOpen Y) [IsStronglyNoetherian a.B]
  [IsStronglyNoetherian d.B]
  (l : b.A ⟶ a.A) (r : c.A ⟶ a.A) (p : d.A ⟶ b.A) (q : d.A ⟶ c.A)
  [IsOpenImmersion l] [IsOpenImmersion r] [IsOpenImmersion p] [IsOpenImmersion q]
  (hl : l ≫ a.j = b.j) (hr : r ≫ a.j = c.j) (hp : p ≫ b.j = d.j) (hq : q ≫ c.j = d.j)
  (hc : ∀ x : a.A, x ∈ Set.range l.base ∨ x ∈ Set.range r.base)
  (hd : Set.range (p ≫ l).base = Set.range l.base ∩ Set.range r.base)
  (hL : ∃ L ∈ spaRationalOpens a.S.plus, Set.range l.base = (L : Set (spa a.S.plus)))
  (hR : ∃ R ∈ spaRationalOpens a.S.plus, Set.range r.base = (R : Set (spa a.S.plus)))
  (he : Effective (a.pull b l).toRingHom (a.pull c r).toRingHom (b.pull d p).toRingHom
    (c.pull d q).toRingHom)

omit [IsStronglyNoetherian a.B] [IsStronglyNoetherian d.B] in
theorem inclusion (u w : AffineOpen X)
    (f : u.A ⟶ b.A) (k : w.A ⟶ d.A)
    (hu : Set.range u.j.base = h.base ⁻¹' Set.range b.j.base) (hf : f ≫ b.j = u.j ≫ h)
    (hw : Set.range w.j.base = h.base ⁻¹' Set.range d.j.base) (hk : k ≫ d.j = w.j ≫ h)
    (heq : p ≫ b.j = d.j) :
    ∃ m : w.A ⟶ u.A, IsOpenImmersion m ∧ m ≫ u.j = w.j ∧ m ≫ f = k ≫ p ∧
      Push (b.pull d p) (b.pull u f) (d.pull w k) (u.pull w m) := by
  have sub : Set.range w.j.base ⊆ Set.range u.j.base := by
    rw [hu, hw, ← heq]
    rintro x ⟨y, hy⟩
    exact ⟨p.base y, hy⟩
  let m := IsOpenImmersion.lift u.j w.j sub
  have hm : m ≫ u.j = w.j := IsOpenImmersion.lift_fac _ _ _
  have hmf : m ≫ f = k ≫ p := by
    rw [← cancel_mono b.j, Category.assoc, hf, ← Category.assoc, hm, Category.assoc, heq, hk]
  refine ⟨m, inferInstance, hm, hmf, preimage_push b d u w p f k m hmf.symm ?_⟩
  exact ((nested h b.j p u.j m f hu hf).mpr (by rw [hm, heq, hw])).ge

include hl hr hp hq hc hd hL hR he in
theorem finite_union (hX : isSheafy X) (hb : FiniteOn h b) (hc' : FiniteOn h c)
    (hd' : FiniteOn h d) : FiniteOn h a := by
  obtain ⟨u, f, hu, hf, hf'⟩ := hb
  obtain ⟨v, g, hv, hg, hg'⟩ := hc'
  obtain ⟨w, k, hw, hk, _⟩ := hd'
  obtain ⟨m, im, hm, hmf, hpm⟩ := inclusion h b d p u w f k hu hf hw hk hp
  obtain ⟨n, in', hn, hng, hqn⟩ := inclusion h c d q v w g k hv hg hw hk hq
  have hpq : p ≫ l = q ≫ r := by
    rw [← cancel_mono a.j, Category.assoc, Category.assoc, hl, hr, hp, hq]
  obtain ⟨E, _, _, _, _, _, _, _, _, S, hS, e, i, j, hfin, hi, hj, hij, h₁, h₂⟩ :=
    Descent.assemble (a.pull b l) (a.pull c r) (b.pull d p) (c.pull d q) (b.pull u f)
      (c.pull v g) (d.pull w k) (u.pull w m) (v.pull w n)
      (by rw [← pull_comp, ← pull_comp, hpq]) (by rw [← pull_comp, ← pull_comp, hmf])
      (by rw [← pull_comp, ← pull_comp, hng]) he hf' hg' w.hS hpm hqn
  obtain ⟨Q, hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le S.isRingOfIntegralElements.isOpen
  let z : AffineOpen (aff S Q hQ) :=
    { B := E, S := S, hS := hS, Q := Q, hQ := hQ, j := 𝟙 _, hj := by infer_instance }
  let e' := a.pairMap z e
  let i' := z.pairMap u i
  let j' := z.pairMap v j
  have ei : f ≫ l = i' ≫ e' := by
    apply a.pull_ext u
    unfold i' e'
    rw [pull_comp a b u, pull_comp a z u, pull_pairMap, pull_pairMap]
    exact hi.symm
  have ej : g ≫ r = j' ≫ e' := by
    apply a.pull_ext v
    unfold j' e'
    rw [pull_comp a c v, pull_comp a z v, pull_pairMap, pull_pairMap]
    exact hj.symm
  have em : m ≫ i' = n ≫ j' := by
    apply z.pull_ext w
    unfold i' j'
    rw [pull_comp z u w, pull_comp z v w, pull_pairMap, pull_pairMap]
    exact hij
  obtain ⟨L, hL, hL'⟩ := hL
  obtain ⟨R, hR, hR'⟩ := hR
  obtain ⟨ii, ii'⟩ := open_of_push a b z u l e' f i'
    (by unfold e' i'; rw [pull_pairMap, pull_pairMap]; exact h₁) ei L hL hL'
  obtain ⟨ij, ij'⟩ := open_of_push a c z v r e' g j'
    (by unfold e' j'; rw [pull_pairMap, pull_pairMap]; exact h₂) ej R hR hR'
  obtain ⟨s, is', hs, hs'⟩ := glue_preimage h a.j l r p u.j v.j m n f g e' i' j' hX
    (sheafy_aff S hS Q hQ) hc hd (by rwa [hl]) (by rwa [hr])
    (by rw [hm, Category.assoc, hl, hp, hw]) (hm.trans hn.symm) em
    (by rwa [hl]) (by rwa [hr]) ii' ij' ei ej
  let z' : AffineOpen X := { z with j := s, hj := is' }
  refine ⟨z', e', hs, hs', ?_⟩
  change (a.pull z (a.pairMap z e)).IsFinite
  rw [pull_pairMap]
  exact hfin

end Binary

end ScottishTwentyFive.Eventual.Rigid
end
