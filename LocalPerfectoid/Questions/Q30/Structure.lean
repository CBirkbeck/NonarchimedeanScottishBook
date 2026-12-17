module

public import LocalPerfectoid.Questions.Q30.Model
public import LocalPerfectoid.Questions.Q30.OuterChart

/-!
# The analytic local ring at the irrational boundary

Every germ comes from one of countably many outer pieces. The maximal
ideal is a nil ideal of bounded exponent but has nonzero powers of every
order. Its cotangent space has countably infinite dimension.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open IsLocalRing Cardinal
variable (F : Type) [Field F]
local instance fieldStructure : NontriviallyNormedField (Fibre F b) := field irrational_b
variable (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p] (P : PairOfDefinition (A F))
    {Ap : Subring (A F)} (hP : P.ringOfDefinition ≤ Ap)
    (hAp : ∀ ⦃z⦄, z ∈ Ap → IsPowerBounded z)

include p in
theorem outer_factors (q : Cuts) :
    ∃ g : RightRing F q →+* GermRing F P hAp,
      Factors P hAp (boundary F hAp) (toRight F q) g := by
  refine factor_of_bounded P hAp _ (chartVariable F q.val) ?_
    (outer_extension F p q.val q.property.1 q.property.2)
  rw [← map_one (boundary F hAp).val.valuation, point_le, map_one, norm_one]
  exact chartVariable_le F q.val q.property.2

include p hP in
theorem stalk_model :
    ∃ f : GermRing F P hAp →+* Ambient (Fibre F b), Function.Injective f ∧
      IsLocalHom (Ambient.base.comp f) ∧
      ∀ z, z ∈ f.range ↔ ∃ q, z ∈ (toEndpoint F q).range :=
  model_of_factors F p P hAp hP
    (fun q ↦ outer_cont F q.val q.property.1 q.property.2)
    (fun q ↦ outer_dense F p q.val q.property.1 q.property.2) (outer_factors F p P hAp)

include p hP in
theorem stalk_structure [IsLocalRing (GermRing F P hAp)] :
    let S := GermRing F P hAp
    ringKrullDim S = 0 ∧ (∀ z ∈ maximalIdeal S, z ^ p = 0) ∧
      ¬IsNilpotent (maximalIdeal S) ∧
      Module.rank (ResidueField S) (CotangentSpace S) = ℵ₀ := by
  have : CharP (Fibre F b) p := section_char _ _ p
  obtain ⟨f, hi, hu, hr⟩ := stalk_model F p P hP hAp
  have hn (x : GermRing F P hAp) (hx : x ∈ maximalIdeal _) : x ^ p = 0 := by
    have he : Ambient.coeff (f x) ∅ = 0 := by
      change (Ambient.base.comp f) x = 0
      by_contra h
      exact hx (isUnit_of_map_unit (Ambient.base.comp f) _ (isUnit_iff_ne_zero.mpr h))
    apply hi
    rw [map_pow, map_zero]
    apply Ambient.ext
    intro s
    rw [Ambient.coeff_pow, he, zero_pow (Fact.out : p.Prime).ne_zero]
    simp
  obtain ⟨v, hv, hg⟩ := kernel_generators F f hi hu hr
  obtain ⟨hm, hd⟩ := (inputs F).large_stalk P hP hAp p
  exact ⟨ringKrullDim_eq_zero_of_maximal_pow p hn, hn, hm,
    le_antisymm (cotangentRank_le_aleph0 v hv hg) hd⟩

end ScottishThirty.Annulus
end
