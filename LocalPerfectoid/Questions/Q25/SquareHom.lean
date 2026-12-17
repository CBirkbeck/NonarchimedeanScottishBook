module
public import LocalPerfectoid.Questions.Q25.AffineSquare
public import LocalPerfectoid.Questions.Q25.RationalTower

/-! # Recognizing open preimages from pushouts of complete Tate pairs -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

namespace AffineOpen

variable {X Y Z W : PreAdicSpace.{0}}

abbrev pairMap (a : AffineOpen Y) (u : AffineOpen X) (f : a.S.Hom u.S) : u.A ⟶ a.A :=
  presentationLimitPreAdicSpacePairComap a.Q u.Q a.hQ u.hQ (u.hS.isSheaf u.Q u.hQ) f

lemma pull_pairMap (a : AffineOpen Y) (u : AffineOpen X) (f : a.S.Hom u.S) :
    a.pull u (a.pairMap u f) = f :=
  presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap _ _ _ _ _ _ _ _

lemma pull_ext (a : AffineOpen Y) (u : AffineOpen X) {f g : u.A ⟶ a.A}
    (h : a.pull u f = a.pull u g) : f = g := by
  apply (presentationLimitPreAdicSpaceHomEquiv a.Q u.Q a.S u.S a.hQ u.hQ
    (u.hS.isSheaf u.Q u.hQ)).injective
  rw [presentationLimitPreAdicSpaceHomEquiv_apply, presentationLimitPreAdicSpaceHomEquiv_apply]
  exact h

lemma pull_comp (a : AffineOpen Y) (u : AffineOpen X) (c : AffineOpen Z)
    (f : u.A ⟶ a.A) (g : c.A ⟶ u.A) :
    a.pull c (g ≫ f) = (u.pull c g).comp (a.pull u f) := by
  unfold pull
  rw [presentationLimitHomPairHom_comp a.Q u.Q c.Q a.S u.S c.S a.hQ u.hQ c.hQ]

def itself (a : AffineOpen X) : AffineOpen a.A :=
  { B := a.B, S := a.S, hS := a.hS, Q := a.Q, hQ := a.hQ, j := 𝟙 _, hj := by infer_instance }

variable (a b : AffineOpen Y) (u : AffineOpen X) (v : AffineOpen Z)
    (l : b.A ⟶ a.A) (f : u.A ⟶ a.A) (g : v.A ⟶ b.A) (r : v.A ⟶ u.A)
    (hp : Push (a.pull b l) (a.pull u f) (b.pull v g) (u.pull v r))

include hp in
theorem unique_lift (d : AffineOpen W) (i : d.A ⟶ b.A) (j : d.A ⟶ u.A)
    (he : i ≫ l = j ≫ f) : ∃! k : d.A ⟶ v.A, k ≫ g = i ∧ k ≫ r = j := by
  have hc := congrArg (a.pull d) he
  rw [pull_comp a b d, pull_comp a u d] at hc
  obtain ⟨φ, ⟨h₁, h₂⟩, hφ⟩ := hp d.B d.S d.hS (b.pull d i) (u.pull d j) hc
  refine ⟨v.pairMap d φ, ⟨b.pull_ext d ?_, u.pull_ext d ?_⟩, fun k hk ↦ v.pull_ext d ?_⟩
  · rw [pull_comp b v d, pull_pairMap, h₁]
  · rw [pull_comp u v d, pull_pairMap, h₂]
  rw [pull_pairMap]
  exact hφ _ ⟨by rw [← pull_comp b v d, hk.1], by rw [← pull_comp u v d, hk.2]⟩

include hp in
theorem open_of_push [IsOpenImmersion l] (hc : g ≫ l = r ≫ f)
    (L : Opens (spa a.S.plus)) (hL : L ∈ spaRationalOpens a.S.plus)
    (hl : Set.range l.base = (L : Set (spa a.S.plus))) :
    IsOpenImmersion r ∧ Set.range r.base = f.base ⁻¹' Set.range l.base := by
  obtain ⟨d, hd⟩ := u.itself.restrict_rational _ (u.comap_rational a f L hL)
  have hd' : Set.range d.j.base = f.base ⁻¹' Set.range l.base := by
    rw [hl, hd]
    exact Set.image_id _
  have hi : Set.range (d.j ≫ f).base ⊆ Set.range l.base := by
    rintro _ ⟨x, rfl⟩
    exact show d.j.base x ∈ f.base ⁻¹' Set.range l.base by rw [← hd']; exact Set.mem_range_self _
  let i := IsOpenImmersion.lift l (d.j ≫ f) hi
  have hi' : i ≫ l = d.j ≫ f := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := unique_lift a b u v l f g r hp d i d.j hi'
  have hr : Set.range r.base ⊆ Set.range d.j.base := by
    rw [hd']
    rintro _ ⟨x, rfl⟩
    exact ⟨g.base x, congrArg (fun m ↦ m.base x) hc⟩
  let t := IsOpenImmersion.lift d.j r hr
  have ht : t ≫ d.j = r := IsOpenImmersion.lift_fac _ _ _
  have h₁ : k ≫ t = 𝟙 _ := by
    rw [← cancel_mono d.j, Category.assoc, ht, hk', Category.id_comp]
  have h₂ : t ≫ k = 𝟙 _ := by
    apply (unique_lift a b u v l f g r hp v g r hc).unique
    · constructor
      · rw [Category.assoc, hk, ← cancel_mono l, Category.assoc, hi', ← Category.assoc, ht, hc]
      · rw [Category.assoc, hk', ht]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  have : IsIso t := ⟨k, h₂, h₁⟩
  refine ⟨ht ▸ (inferInstance : IsOpenImmersion (t ≫ d.j)), Set.Subset.antisymm ?_ ?_⟩
  · rwa [← hd']
  rw [← hd']
  rintro _ ⟨x, rfl⟩
  exact ⟨k.base x, congrArg (fun m ↦ m.base x) hk'⟩

end AffineOpen

end ScottishTwentyFive.Eventual.Rigid
end
