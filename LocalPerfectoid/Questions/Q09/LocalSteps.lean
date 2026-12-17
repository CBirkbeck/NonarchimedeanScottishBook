module

public import LocalPerfectoid.Questions.Q09.Steps

/-! # Strict iterated graph quotients on a branch neighbourhood

A single perturbed denominator and a single small translation suffice
throughout the iteration. Each quotient has the canonical additive
uniformity. The equations retain the original, unperturbed coefficients.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber Topology Laurent

variable {R : Type} [CommRing R] {A : Type} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A]

/-- Simple root of a polynomial with integral coefficients, one equal to one. -/
def Simple (b : A) : Prop :=
  ∃ (F : A[X]) (k : ℕ), (∀ i, IsPowerBounded (F.coeff i)) ∧
    F.coeff k = 1 ∧ F.eval b = 0 ∧ IsUnit (F.derivative.eval b)

theorem Simple.map {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {b : A} (hb : Simple b) {φ : A →+* B} (hc : Continuous φ) :
    Simple (φ b) := by
  obtain ⟨F, k, hF, hk, he, hd⟩ := hb
  refine ⟨F.map φ, k, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [coeff_map]
    exact (hF i).map_of_isTateRing hc.continuousAt
  · rw [coeff_map, hk, map_one]
  · rw [eval_map_apply, he, map_zero]
  rw [derivative_map, eval_map_apply]
  exact hd.map _

abbrev includeBase (φ : R →+* A) (g f : R) : A →+* Mod (equation φ g f) :=
  (Laurent.π _).comp c

theorem continuous_includeBase (φ : R →+* A) (g f : R) :
    Continuous (includeBase φ g f) :=
  (QuotientRing.isOpenQuotientMap_mk _).continuous.comp (continuous_weightedC _)

theorem new_fraction (φ : R →+* A) (g f : R) :
    ∃ y, nextMap φ g f g * y = nextMap φ g f f ∧ IsPowerBounded y := by
  refine ⟨Laurent.π (equation φ g f) t, ?_, (isPowerBounded_weightedX_one_weight 0).quotientMk _⟩
  change Laurent.π _ (c (φ g)) * Laurent.π _ t = Laurent.π _ (c (φ f))
  rw [← map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))

section
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T0Space B] [IsUniform B]

/-- Iterate with the first fraction already present. -/
theorem numerator_steps (g q : R) (fs : List R) (φ : R →+* B)
    (δ y d : B) (hδ : IsTopologicallyNilpotent δ)
    (hu : IsUnit (φ g + φ q * δ)) (hy : φ g * y = φ q) (hp : IsPowerBounded y)
    (hd : IsPowerBounded d)
    (hs : ∀ f ∈ fs, ∃ b, (b - d) * (φ g + φ q * δ) = φ f ∧ Simple b) :
    Steps g fs φ := by
  induction fs generalizing B with
  | nil => simp only [Steps]
  | cons f fs ih =>
    obtain ⟨b, hb, F, k, hF, hk, he, he'⟩ := hs f List.mem_cons_self
    obtain ⟨h1, h2⟩ := numerator_cut (φ g) (φ q) δ y (φ f) d b hδ hu hy hp hd hb F hF hk he he'
    rw [Steps]
    refine ⟨h1, h2, ?_⟩
    let C := Mod (equation φ g f)
    let : UniformSpace C := IsTopologicalAddGroup.rightUniformSpace C
    have : IsUniformAddGroup C := isUniformAddGroup_of_addCommGroup
    obtain ⟨h3, h4⟩ := complete_mod (g := equation φ g f) h1
    let u := includeBase φ g f
    have hc : Continuous u := continuous_includeBase φ g f
    have hg : u (φ g + φ q * δ) = nextMap φ g f g + nextMap φ g f q * u δ := by
      rw [map_add, map_mul]; rfl
    refine ih (nextMap φ g f) (u δ) (u y) (u d) (hδ.map hc) (hg ▸ hu.map u)
      ?_ (hp.map_of_isTateRing hc.continuousAt) (hd.map_of_isTateRing hc.continuousAt) ?_
    · exact (map_mul u _ _).symm.trans (congrArg u hy)
    intro a ha
    obtain ⟨z, hz, hz'⟩ := hs a (List.mem_cons_of_mem _ ha)
    refine ⟨u z, ?_, hz'.map hc⟩
    rw [← hg, ← map_sub, ← map_mul, hz]
    rfl

/-- All the graph steps, including the initial floor on the denominator. -/
theorem graph_steps (g q : R) (fs : List R) (φ : R →+* B)
    (δ d : B) (hδ : IsTopologicallyNilpotent δ)
    (hu : IsUnit (φ g + φ q * δ)) (hd : IsPowerBounded d)
    (h0 : ∃ b, b * (φ g + φ q * δ) = φ q ∧ Simple b)
    (hs : ∀ f ∈ fs, ∃ b, (b - d) * (φ g + φ q * δ) = φ f ∧ Simple b) :
    Steps g (q :: fs) φ := by
  obtain ⟨b, hb, F, k, hF, hk, he, he'⟩ := h0
  obtain ⟨h1, h2⟩ := denominator_cut (φ g) (φ q) δ b hδ hu hb F hF hk he he'
  rw [Steps]
  refine ⟨h1, h2, ?_⟩
  let C := Mod (equation φ g q)
  let : UniformSpace C := IsTopologicalAddGroup.rightUniformSpace C
  have : IsUniformAddGroup C := isUniformAddGroup_of_addCommGroup
  obtain ⟨h3, h4⟩ := complete_mod (g := equation φ g q) h1
  let u := includeBase φ g q
  have hc : Continuous u := continuous_includeBase φ g q
  have hg : u (φ g + φ q * δ) = nextMap φ g q g + nextMap φ g q q * u δ := by
    rw [map_add, map_mul]; rfl
  obtain ⟨y, hy, hp⟩ := new_fraction φ g q
  refine numerator_steps g q fs (nextMap φ g q) (u δ) y (u d) (hδ.map hc)
    (hg ▸ hu.map u) hy hp (hd.map_of_isTateRing hc.continuousAt) ?_
  intro a ha
  obtain ⟨z, hz, hz'⟩ := hs a ha
  refine ⟨u z, ?_, hz'.map hc⟩
  rw [← hg, ← map_sub, ← map_mul, hz]
  rfl

end

end ScottishNine.Branch
end
