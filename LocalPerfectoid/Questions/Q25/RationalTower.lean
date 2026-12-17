module
public import LocalPerfectoid.Questions.Q25.WindowOpen
public import LocalPerfectoid.Questions.Q25.AffineTower

/-! # Rational refinement of full affine inverse-image towers -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y : PreAdicSpace.{0}}

theorem AffineOpen.comap_rational (a : AffineOpen X) (b : AffineOpen Y) (g : a.A ⟶ b.A)
    (U : Opens (spa b.S.plus)) (hU : U ∈ spaRationalOpens b.S.plus) :
    (Opens.map g.base).obj U ∈ spaRationalOpens a.S.plus := by
  let φ := presentationLimitHomPairHom b.Q a.Q b.S a.S b.hQ a.hQ g
  have e : g.base = spaComapTopHom φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus := by
    rw [← presentationLimitPreAdicSpacePairComap_base b.Q a.Q b.hQ a.hQ (a.hS.isSheaf a.Q a.hQ) φ]
    unfold φ
    rw [presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom]
  rw [e]
  exact rational_preimage b.S a.S φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus hU

/-- Rational subdomains are pulled back inside the chosen presentation. -/
theorem AffineOpen.rational_image_pull (F : X ⟶ Y) (a : AffineOpen X) (b : AffineOpen Y)
    (h : Set.range a.j.base = F.base ⁻¹' Set.range b.j.base)
    (U : Opens (spa b.S.plus)) (hU : U ∈ spaRationalOpens b.S.plus) :
    ∃ D ∈ spaRationalOpens a.S.plus, a.j.base '' (D : Set (spa a.S.plus)) =
      F.base ⁻¹' (b.j.base '' (U : Set (spa b.S.plus))) := by
  have hr : Set.range (a.j ≫ F).base ⊆ Set.range b.j.base := by
    rintro _ ⟨x, rfl⟩
    exact show a.j.base x ∈ F.base ⁻¹' Set.range b.j.base by rw [← h]; exact Set.mem_range_self x
  let g := IsOpenImmersion.lift b.j (a.j ≫ F) hr
  have he : g ≫ b.j = a.j ≫ F := IsOpenImmersion.lift_fac _ _ _
  have e (x : a.A) : b.j.base (g.base x) = F.base (a.j.base x) :=
    congrArg (fun k ↦ k.base x) he
  refine ⟨_, a.comap_rational b g U hU, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g.base y, hy, e y⟩
  · rintro ⟨z, hz, hz'⟩
    have hx : x ∈ Set.range a.j.base := by rw [h]; exact ⟨z, hz'⟩
    obtain ⟨y, rfl⟩ := hx
    have hzy : z = g.base y := b.j.isOpenEmbedding.injective (hz'.trans (e y).symm)
    exact ⟨y, show g.base y ∈ U from hzy ▸ hz, rfl⟩

/-- Once the full preimage of one affinoid open is affinoid, so is
the full preimage of every rational subdomain of that open. -/
theorem AffineOpen.rational_inverse (f : X ⟶ Y) (a : AffineOpen X) (b : AffineOpen Y)
    (h : Set.range a.j.base = f.base ⁻¹' Set.range b.j.base)
    (U : Opens (spa b.S.plus)) (hU : U ∈ spaRationalOpens b.S.plus) :
    ∃ d : AffineOpen X, Set.range d.j.base = f.base ⁻¹' (b.j.base '' (U : Set (spa b.S.plus))) := by
  obtain ⟨D, hD, hD'⟩ := AffineOpen.rational_image_pull f a b h U hU
  obtain ⟨d, hd⟩ := a.restrict_rational D hD
  exact ⟨d, hd.trans hD'⟩

/-- A rational cylinder at any stage of a full affine inverse-image tower
starts another such tower. No condition on other affinoids is needed. -/
theorem rational_preimages (F : X ⟶ X) (V : Opens X) (hV : AffinePreimages F V)
    (n : ℕ) (b : AffineOpen X) (he : Set.range b.j.base = {x | (F.base)^[n] x ∈ V})
    (U : Opens (spa b.S.plus)) (hU : U ∈ spaRationalOpens b.S.plus) :
    ∃ W : Opens X, (W : Set X) = b.j.base '' (U : Set (spa b.S.plus)) ∧
      AffinePreimages F W := by
  obtain ⟨a, ha⟩ := (affine_preimages_iff F V).mp hV
  obtain ⟨d, hd⟩ := b.restrict_rational U hU
  refine ⟨d.U, hd, ?_⟩
  apply (affine_preimages_iff F d.U).mpr
  refine Classical.axiomOfChoice (r := fun (m : ℕ) (c : AffineOpen X) ↦
    Set.range c.j.base = {x | (F.base)^[m] x ∈ d.U}) ?_
  intro m
  have h : Set.range (a (n + m)).j.base = (iterateMap F m).base ⁻¹' Set.range b.j.base := by
    rw [ha, he]
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, iterate_base, Function.iterate_add_apply]
  obtain ⟨c, hc⟩ := AffineOpen.rational_inverse (iterateMap F m) (a (n + m)) b h U hU
  refine ⟨c, hc.trans ?_⟩
  rw [← hd]
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, iterate_base]
  rfl

end ScottishTwentyFive.Eventual.Rigid
end
