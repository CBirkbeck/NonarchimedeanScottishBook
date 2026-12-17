module

public import LocalPerfectoid.Questions.Q30.Factor
public import LocalPerfectoid.Questions.Q30.Linear
public import LocalPerfectoid.Questions.Q30.Outer
public import LocalPerfectoid.Questions.Q30.OuterKernel

/-!
# Realising the stalk inside the outer square-free algebra

The stalk map is injective because every germ factors through an outer
annulus and each of those annuli embeds coefficientwise. Its image is
the union of these images as the rational cut tends to the outer endpoint.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open IsLocalRing Cardinal
variable (F : Type) [Field F]
local instance fieldModel : NontriviallyNormedField (Fibre F b) := field irrational_b

/-- The countable family of rational cuts separating the two endpoints. -/
abbrev Cuts := {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}
abbrev RightRing (q : Cuts) := ↥(piece F q.property.2.le q.property.2)
abbrev toRight (q : Cuts) : A F →+* RightRing F q :=
  fromGlobal q.property.1.le q.property.2.le le_rfl q.property.2

def toEndpoint (q : Cuts) : RightRing F q →+* Ambient (Fibre F b) :=
  (Ambient.map (ev q.property.2.le le_rfl) (ev_cont _ _)).comp (piece F _ q.property.2).subtype

theorem toEndpoint_cont (q : Cuts) : Continuous (toEndpoint F q) :=
  (Ambient.continuous_map _ (ev_cont q.property.2.le le_rfl)).comp continuous_subtypeVal

theorem toEndpoint_injective (q : Cuts) : Function.Injective (toEndpoint F q) :=
  (Ambient.map_injective (hf := ev_cont q.property.2.le le_rfl)
    (ev_inj _ _)).comp Subtype.val_injective

theorem toEndpoint_comp (q : Cuts) : (toEndpoint F q).comp (toRight F q) = (inputs F).lift := by
  apply RingHom.ext
  intro x
  apply Ambient.ext
  intro s
  exact ev_res q.property.1.le q.property.2.le le_rfl q.property.2.le le_rfl (atSet s x)

variable (p : ℕ) [Fact p.Prime] [CharP F p] (P : PairOfDefinition (A F)) {Ap : Subring (A F)}
  (hAp : ∀ ⦃z⦄, z ∈ Ap → IsPowerBounded z)

abbrev boundary := point hAp (inputs F).coordinates.ρ (inputs F).coordinates.continuous_scalar
abbrev GermRing := Stalk P (boundary F hAp)

include p in
theorem outer_representative
    (hc : ∀ q, Continuous (toRight F q))
    (g : ∀ q, RightRing F q →+* GermRing F P hAp)
    (hg : ∀ q, Factors P hAp (boundary F hAp) (toRight F q) (g q))
    (z : GermRing F P hAp) : ∃ q, ∃ y, g q y = z := by
  obtain ⟨i, hi⟩ := factor_germ P hAp (x := boundary F hAp) z
  let t := i.val.pres
  obtain ⟨_, hn, hd⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp i.property)
  have hden : (boundary F hAp).val.valuation t.den ≠ 0 :=
    fun h ↦ hd ((valuation_le_iff _ _ _).mp (by rw [h, map_zero]))
  obtain ⟨q, hl, hr, hu, hb⟩ := outer_bounds F p t.den t.num
    (point_ne hAp _ (inputs F).coordinates.continuous_scalar _ hden)
    (fun x hx ↦ (point_le hAp _ (inputs F).coordinates.continuous_scalar _ _).mp
      ((valuation_le_iff _ _ _).mpr (hn x hx)))
  let j : Cuts := ⟨q, hl, hr⟩
  obtain ⟨y, hy, _⟩ := hi _ (toRight F j) (hc j) hu hb
  exact ⟨j, y, hy _ (hg j)⟩

variable (hP : P.ringOfDefinition ≤ Ap)

include p hP in
theorem model_of_factors (hc : ∀ q, Continuous (toRight F q)) (hd : ∀ q, DenseRange (toRight F q))
    (hg : ∀ q, ∃ g : RightRing F q →+* GermRing F P hAp,
      Factors P hAp (boundary F hAp) (toRight F q) g) :
    ∃ f : GermRing F P hAp →+* Ambient (Fibre F b), Function.Injective f ∧
      IsLocalHom (Ambient.base.comp f) ∧
      ∀ z, z ∈ f.range ↔ ∃ q, z ∈ (toEndpoint F q).range := by
  have : CharP (Fibre F b) p := section_char _ _ p
  let v := (inputs F).evaluator hAp p
  obtain ⟨f, hf⟩ := v.exists_stalk P hAp
  choose g hg using hg
  have cover := outer_representative F p P hAp hc g hg
  have he (q : Cuts) : f.comp (g q) = toEndpoint F q :=
    (hg q).eval (hd q) v f hf _ (toEndpoint_cont F q) (toEndpoint_comp F q)
  refine ⟨f, ?_, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨q, y, rfl⟩ := cover x
    have h : toEndpoint F q y = 0 := by rw [← he]; exact hx
    rw [(toEndpoint_injective F q) (h.trans (map_zero _).symm), map_zero]
  · apply Evaluator.isLocalHom P hP hAp _ (inputs F).coordinates.continuous_scalar
      ((inputs F).scalarEvaluator hAp) rfl
    intro i a
    rw [RingHom.comp_apply, hf]
    exact (inputs F).scalar_projection P hAp p i a
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨q, y, rfl⟩ := cover x
      exact ⟨q, y, DFunLike.congr_fun (he q).symm y⟩
    · rintro ⟨q, y, rfl⟩
      exact ⟨g q y, DFunLike.congr_fun (he q) y⟩

variable {S : Type} [CommRing S] [IsLocalRing S]

/-- The countably many finite sets of free coordinates span the maximal ideal. -/
theorem kernel_generators
    (f : S →+* Ambient (Fibre F b)) (hi : Function.Injective f)
    (hu : IsLocalHom (Ambient.base.comp f))
    (hr : ∀ z, z ∈ f.range ↔ ∃ q, z ∈ (toEndpoint F q).range) :
    ∃ v : Cuts × ℕ → S, (∀ i, v i ∈ maximalIdeal S) ∧
      ∀ x ∈ maximalIdeal S, x ∈ Ideal.span (Set.range v) := by
  have hr' (q : Cuts) (y : RightRing F q) : ∃ t, f t = toEndpoint F q y :=
    (hr _).mpr ⟨q, y, rfl⟩
  choose g hg using hr'
  have hn (z : S) : z ∈ maximalIdeal S ↔ Ambient.coeff (f z) ∅ = 0 := by
    change ¬IsUnit z ↔ (Ambient.base.comp f) z = 0
    rw [← isUnit_map_iff (Ambient.base.comp f), isUnit_iff_ne_zero, not_not]
  let v (i : Cuts × ℕ) := g i.1 (outerEpsilon F i.1.property.2 i.2)
  refine ⟨v, fun i ↦ (hn _).mpr ?_, ?_⟩
  · rw [show f (v i) = _ from hg i.1 (outerEpsilon F i.1.property.2 i.2)]
    change ev i.1.property.2.le le_rfl (Ambient.coeff (outerEpsilon F i.1.property.2 i.2).val ∅) = _
    rw [outerEpsilon_empty, map_zero]
  · intro x hx
    obtain ⟨q, y, hy⟩ := (hr (f x)).mp ⟨x, rfl⟩
    have he := (hn x).mp hx
    rw [← hy] at he
    have hz : Ambient.coeff y.val ∅ = 0 := by
      apply ev_inj q.property.2.le le_rfl
      rw [map_zero]
      exact he
    obtain ⟨w, hw⟩ := outerKernel_generated F q.property.2 y hz
    have H : x = ∑ i ∈ free q.property.2, v (q, i) * g q (w i) := by
      apply hi
      rw [← hy, hw, map_sum, map_sum]
      simp only [v, map_mul, hg]
    rw [H]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(q, i), rfl⟩)

end ScottishThirty.Annulus
end
