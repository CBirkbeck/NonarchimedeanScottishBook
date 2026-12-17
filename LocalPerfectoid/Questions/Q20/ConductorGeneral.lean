module

public import LocalPerfectoid.Questions.Q20.ConductorClosed
public import LocalPerfectoid.Questions.Q20.Double
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
import TauCeti.RingTheory.Huber.Prod

/-! # Closedness of finitely generated radical ideals in complete Tate rings

A common power of the source pseudouniformizer gives compatible Tate
gauges. The radical conductor bound thus applies even to a nonuniform
target. Apply this to the double of a ring along a finitely generated
ideal, equipped with its finite module topology.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open Filter Topology Function TauCeti TauCeti.Huber

section General

variable {R S : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsHuberRing S] [CompleteSpace S] [T2Space S]

/-- A radical conductor is closed for a continuous injection of complete
Hausdorff Tate rings. Neither ring need be uniform. -/
theorem conductor_closed_general (g : R →+* S) (hg : Continuous g) (hi : Injective g)
    (h : ∀ x : S, (∀ y, x ^ 2 * y ∈ Set.range g) → ∀ y, x * y ∈ Set.range g) :
    IsClosed (conductorIdeal g : Set S) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (TateNormDatum R))
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := S)
  have hp := d.isTopologicallyNilpotent_pseudoUniformizer
  have ht : Tendsto (fun n : ℕ ↦ g d.pseudoUniformizer ^ n) atTop (𝓝 0) := hp.map hg
  obtain ⟨n, hn, hm⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (P.isOpen_ringOfDefinition.mem_nhds (Subring.zero_mem _)))).exists
  let π := d.pseudoUniformizer ^ n
  have hπ : IsTopologicallyNilpotent (π : R) := by
    unfold π
    rw [Units.val_pow_eq_pow_val]
    exact hp.pow hn.ne'
  let dR : TateNormDatum R :=
    { d with
      pseudoUniformizer := π
      isTopologicallyNilpotent_pseudoUniformizer := hπ
      pseudoUniformizer_mem := by
        change ((d.pseudoUniformizer ^ n : Rˣ) : R) ∈ _
        rw [Units.val_pow_eq_pow_val]
        exact d.ringOfDefinition.pow_mem d.pseudoUniformizer_mem n }
  let dS : TateNormDatum S :=
    { ringOfDefinition := P.ringOfDefinition
      isOpen_ringOfDefinition := P.isOpen_ringOfDefinition
      isBounded_ringOfDefinition := P.isBounded_ringOfDefinition
      pseudoUniformizer := Units.map g.toMonoidHom π
      isTopologicallyNilpotent_pseudoUniformizer := hπ.map hg
      pseudoUniformizer_mem := by
        change g ((d.pseudoUniformizer ^ n : Rˣ) : R) ∈ _
        rw [Units.val_pow_eq_pow_val, map_pow]
        exact hm
      radius := d.radius
      radius_pos := d.radius_pos
      radius_lt_one := d.radius_lt_one }
  let := tateNormedCommRing dR
  let := tateNormedCommRing dS
  have := isUltrametricDist_tateNormedCommRing dS
  exact closed_of_norms g d.radius_pos d.radius_lt_one π
    (by simpa only [norm_tateNormedCommRing] using tateNorm_pseudoUniformizer_mul dR)
    (by simpa only [norm_tateNormedCommRing, dS, Units.coe_map, RingHom.coe_toMonoidHom]
      using tateNorm_pseudoUniformizer_mul dS)
    hg hi (by simpa only [norm_tateNormedCommRing] using tateNorm_one_le dS) h

end General

namespace Double

variable {E : Type} [CommRing E] (I : Ideal E)

/-- The conductor of the double in the product is exactly the product
of two copies of the gluing ideal. -/
theorem conductor_iff (x : E × E) :
    x ∈ conductorIdeal (ring E I).val.toRingHom ↔ x.1 ∈ I ∧ x.2 ∈ I := by
  have hrange (z : E × E) :
      z ∈ Set.range (ring E I).val.toRingHom ↔ z.1 - z.2 ∈ I := by
    rw [← mem E I]
    exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  constructor
  · intro h
    exact ⟨by simpa using (hrange _).mp (h (1, 0)),
      by simpa using (hrange _).mp (h (0, 1))⟩
  · rintro ⟨h₁, h₂⟩ y
    exact (hrange _).mpr (I.sub_mem (I.mul_mem_right y.1 h₁) (I.mul_mem_right y.2 h₂))

theorem conductor_radical (hI : I.IsRadical) (x : E × E)
    (h : x ^ 2 ∈ conductorIdeal (ring E I).val.toRingHom) :
    x ∈ conductorIdeal (ring E I).val.toRingHom := by
  obtain ⟨h₁, h₂⟩ := (conductor_iff I _).mp h
  exact (conductor_iff I _).mpr ⟨hI ⟨2, h₁⟩, hI ⟨2, h₂⟩⟩

end Double

open Double

variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]

/-- Every finitely generated radical ideal of a complete Hausdorff
Tate ring is closed. -/
theorem closed_of_fg_radical (I : Ideal E) (hf : I.FG) (hr : I.IsRadical) :
    IsClosed (I : Set E) := by
  let B := ↥(Double.ring E I)
  have : Module.Finite E B := Double.finite E I hf
  let : TopologicalSpace B := moduleTopology E B
  have : IsModuleTopology E B := ⟨rfl⟩
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing E B
  let : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B := completeSpace_moduleTopology (A := E) (M := B)
  have : IsHuberRing B := IsHuberRing.of_isModuleTopology (A := E)
  have : IsTateRing B := IsTateRing.of_continuous (continuous_algebraMap E B)
  let g : B →+* E × E := (Double.ring E I).val.toRingHom
  have hg : Continuous g := IsModuleTopology.continuous_of_ringHom (R := E) g
    (continuous_id.prodMk continuous_id)
  have hi : Injective g := Subtype.val_injective
  have : T2Space B := T2Space.of_injective_continuous hi hg
  have hc := conductor_closed_general g hg hi (Double.conductor_radical I hr)
  have he : (I : Set E) = (fun x : E ↦ (x, x)) ⁻¹' (conductorIdeal g : Set (E × E)) := by
    ext x
    exact ((Double.conductor_iff I (x, x)).trans (and_self_iff (a := x ∈ I))).symm
  rw [he]
  exact hc.preimage (continuous_id.prodMk continuous_id)

end ScottishTwenty.Ordinary
end
