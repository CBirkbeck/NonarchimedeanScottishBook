module
public import LocalPerfectoid.Questions.Q20.ScalePoint

/-! # A normalized Laurent cut and quantitative inversion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid Regions
open ScottishNine.Laurent Topology

variable {A : Type} [NormedCommRing A] [CompleteSpace A] [IsTateRing A]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (u : Scale A c) (ha : IsPowMul (‖·‖ : A → ℝ))
    (n : ℕ)

include ha hc hc' in
/-- An actual Laurent cover with synchronized scales, including possibly
empty pieces. The diagonal only needs to induce the topology since this
already implies isometry for the given norms. -/
theorem scale_cut (y : A) :
    ∃ (B C E : Type) (_ : NormedCommRing B) (_ : NormedCommRing C) (_ : NormedCommRing E)
      (_ : IsUltrametricDist B) (_ : IsUltrametricDist C) (_ : CompleteSpace B)
      (_ : IsTateRing B) (_ : IsPerfectoidTateRing p B)
      (l : A →+* B) (r : A →+* C) (s : B →+* E) (t : C →+* E) (v : Scale B c),
      StrictCut l r s t ∧ IsPowMul (‖·‖ : B → ℝ) ∧ l (u.u : A) = (v.u : B) ∧
      ‖l y‖ ≤ c ^ n ∧ (∃ b, r y * b = 1 ∧ ‖b‖ ≤ c⁻¹ ^ n) ∧
      (∀ x, ‖x‖ = max ‖l x‖ ‖r x‖) ∧ (∀ x, ‖s x‖ ≤ ‖x‖) ∧ (∀ x, ‖t x‖ ≤ ‖x‖) ∧
      ∀ z : E, ∃ x y, s x - t y = z ∧ ‖x‖ ≤ c⁻¹ ^ 2 * ‖z‖ ∧ ‖y‖ ≤ c⁻¹ ^ 2 * ‖z‖ := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let π := u.u
  have hπ : IsTopologicallyNilpotent (π : A) := (u.pseudo hc').isTopologicallyNilpotent
  let hL := inner_open P π y n
  let hR := outer_open P π y n
  let hE := edge_open P π y n
  let := gauge p π hπ hc hc' _ hL
  let := gauge p π hπ hc hc' _ hR
  let := gauge p π hπ hc hc' _ hE
  let v := gaugeScale p π hπ hc hc' _ hL
  let w := gaugeScale p π hπ hc hc' _ hR
  let k := gaugeScale p π hπ hc hc' _ hE
  have hpB := gauge_pow p π hπ hc hc' _ hL
  have hpC := gauge_pow p π hπ hc hc' _ hR
  have hpE := gauge_pow p π hπ hc hc' _ hE
  have H := base_cut P π y n
  have hb := (base_inside P π y n).2.1
  have hu := (base_exterior P π y n).2.1
  obtain ⟨b, hb₀, hb₁⟩ := ratio_inv hc hc' π y _ w hpC rfl n hu
  refine ⟨_, _, _, _, _, _, gauge_ultra p π hπ hc hc' _ hL, gauge_ultra p π hπ hc hc' _ hR,
    inferInstance, inferInstance, sections_perfectoid p _ hL, _, _, _, _, v, H, hpB, rfl,
    ratio_bound hc hc' π y _ v hpB rfl n hb, ⟨b, hb₀, by rwa [inv_pow]⟩,
    u.norm_pair v w hc hc' ha hpB hpC _ _ rfl rfl H.diagonal.isInducing,
    res_le p π hπ hc hc' hL hE _, res_le p π hπ hc hc' hR hE _, ?_⟩
  exact norm_cut (p := p) H _ hb hu (by rw [res_sectionMap]; exact base_overlap ..)
    (π : A) hπ hc hc' v w k rfl rfl (res_apply (edge_inner P π y n) _) hpB hpC hpE

omit [CompleteSpace A] [IsPerfectoidTateRing p A] in
/-- Pull back a normalized point along a continuous restriction that
preserves the chosen unit. -/
theorem Scale.pull {B : Type} [NormedCommRing B] [IsTateRing B] (v : Scale B c) (l : A →+* B)
    (he : l (u.u : A) = (v.u : B)) (hl : Continuous l) {α : MulRingSeminorm B}
    (hna : IsNonarchimedean α) (hcont : Continuous α)
    (hpb : ∀ b : powerBoundedSubring B, α (b : B) ≤ 1) (hval : α (v.u : B) = c) :
    IsNonarchimedean (α.comp l) ∧ Continuous (α.comp l) ∧
      (∀ b : powerBoundedSubring A, α.comp l (b : A) ≤ 1) ∧ α.comp l (u.u : A) = c := by
  refine ⟨fun x y ↦ ?_, ?_, fun b ↦ ?_, by rw [MulRingSeminorm.comp_apply, he, hval]⟩
  · simp only [MulRingSeminorm.comp_apply, map_add]
    exact hna _ _
  · rw [show ⇑(α.comp l) = α ∘ l from funext (MulRingSeminorm.comp_apply α l)]
    exact hcont.comp hl
  rw [MulRingSeminorm.comp_apply]
  exact hpb ⟨_, mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp b.property).map_of_isTateRing hl.continuousAt)⟩

include ha hc hc' p in
/-- A strict positive lower bound gives a controlled inverse by the
triviality of the small side of a second Laurent cut. -/
theorem shell_inverse (z : A)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (u.u : A) = c → c ^ n < v z) :
    ∃ b, z * b = 1 ∧ ‖b‖ ≤ c⁻¹ ^ n := by
  obtain ⟨B, C, E, _, _, _, _, _, _, _, _, l, r, s, t, v, H, hpB, he, hz, ⟨b, hb, hb'⟩, hn, _⟩ :=
    scale_cut p hc hc' u ha n z
  have hB : Subsingleton B := by
    by_contra! hne
    obtain ⟨α, hna, hcont, hpb, hval, hle, _⟩ := v.attain hc hc' hpB (l z)
    obtain ⟨hna', hcont', hpb', hval'⟩ := u.pull v l he H.cl hna hcont hpb hval
    apply (h _ hna' hcont' hpb' hval').not_ge
    rw [MulRingSeminorm.comp_apply]
    exact (hle _).trans hz
  have h01 : (0 : E) = 1 := (map_zero s).symm.trans
    ((congrArg s (Subsingleton.elim 0 1)).trans (map_one s))
  have : Subsingleton E := subsingleton_of_zero_eq_one h01
  obtain ⟨a, h₁, h₂⟩ := H.glue 0 b (Subsingleton.elim ..)
  refine ⟨a, H.sep _ _ (Subsingleton.elim ..) (by rw [map_mul, h₂, hb, map_one]), ?_⟩
  rw [hn, h₁, h₂, norm_zero, max_eq_right (norm_nonneg _)]
  exact hb'

end ScottishTwenty.Shell
end
