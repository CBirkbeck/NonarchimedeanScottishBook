module

public import LocalPerfectoid.Shared.RationalChart
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction

/-!
# Perfect rational charts by comparison

Suppose the structure map of a completed rational localisation factors through
a perfect complete Tate ring of characteristic p. Localising the comparison ring
at the images of the same fractions gives a perfect ring by Tau Ceti. The
original completed localisation is its retract, hence is itself perfect. Only
one of the two composites needs to be checked for this conclusion.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid

noncomputable section

/-- Bijectivity of taking powers passes to a ring retract. -/
theorem perfectRing_of_retract {R S : Type*} [CommRing R] [CommRing S]
    (p : ℕ) [PerfectRing S p] (f : R →+* S) (g : S →+* R)
    (h : g.comp f = RingHom.id R) : PerfectRing R p := by
  have e (x : R) : g (f x) = x := RingHom.congr_fun h x
  have hp := PerfectRing.bijective_frobenius (R := S) (p := p)
  constructor
  constructor
  · intro x y hxy
    change x ^ p = y ^ p at hxy
    have he : f x = f y := hp.1 (by simpa only [map_pow] using congrArg f hxy)
    exact (e x).symm.trans ((congrArg g he).trans (e y))
  · intro x
    obtain ⟨y, hy⟩ := hp.2 (f x)
    change y ^ p = f x at hy
    exact ⟨g y, by change (g y) ^ p = x; rw [← map_pow, hy, e]⟩

namespace RationalChart

variable {A : Type*} [CommRing A] (c : RationalChart A)

/-- Use the same fractions after applying a homomorphism to the base ring. -/
def push {B : Type*} [CommRing B] (φ : A →+* B) : RationalChart B := by
  classical
  refine ⟨φ c.den, c.nums.image φ, ?_⟩
  rw [Finset.coe_image, ← Ideal.map_span, c.span, Ideal.map_top]

@[simp] theorem push_den {B : Type*} [CommRing B] (φ : A →+* B) :
    (c.push φ).den = φ c.den := rfl

@[simp] theorem mem_push_nums {B : Type*} [CommRing B] (φ : A →+* B) (x : B) :
    x ∈ (c.push φ).nums ↔ ∃ y ∈ c.nums, φ y = x := by
  classical
  exact Finset.mem_image

variable [TopologicalSpace A] [IsTopologicalRing A] (P : PairOfDefinition A)

/-- The genuine Huber completion of the chart. -/
abbrev model := ratLoc P c.nums c.den (c.hden P)

/-- The canonical map into the completed rational localisation. -/
abbrev ι : A →+* c.model P :=
  P.toCompletionLoc c.nums c.den (Localization.Away c.den) (c.hden P)

theorem continuous_ι : Continuous (c.ι P) :=
  P.continuous_toCompletionLoc c.nums c.den (Localization.Away c.den) (c.hden P)

theorem isUnit_ι : IsUnit (c.ι P c.den) :=
  P.isUnit_toCompletionLoc_of_dvd c.nums c.den (Localization.Away c.den) (c.hden P) dvd_rfl

theorem isPowerBounded_fraction (x : A) (hx : x ∈ c.nums) :
    IsPowerBounded (c.ι P x * ↑(c.isUnit_ι P).unit⁻¹) :=
  P.isPowerBounded_toCompletionLoc_mul_unit_inv c.nums c.den
    (Localization.Away c.den) (c.hden P) (mul_one _).symm (c.isUnit_ι P) (by simpa using hx)

/-- A convenient form of the universal property for a finite chart. -/
theorem extend {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [NonarchimedeanRing D] [CompleteSpace D] [T2Space D]
    (ψ : A →+* D) (hψ : Continuous ψ) (hu : IsUnit (ψ c.den))
    (hb : ∀ x ∈ c.nums, IsPowerBounded (ψ x * ↑hu.unit⁻¹)) :
    ∃ g : c.model P →+* D, Continuous g ∧ g.comp (c.ι P) = ψ :=
  (P.existsUnique_continuous_ringHom_completion_locTopology c.nums c.den
    (Localization.Away c.den) (c.hden P) hψ.continuousAt hu hb).exists

theorem eq_id (g : c.model P →+* c.model P) (hg : Continuous g)
    (he : g.comp (c.ι P) = c.ι P) : g = RingHom.id _ :=
  P.eq_id_of_comp_toCompletionLoc_eq_self c.nums c.den
    (Localization.Away c.den) (c.hden P) g hg he

variable {B : Type*} [CommRing B] [UniformSpace B] [IsTopologicalRing B]

/-- A factorisation through B makes the completed chart a retract of the
completed chart over B. In both directions the prescribed fractions are
automatically power-bounded. -/
theorem retract_of_factor (Q : PairOfDefinition B) (φ : A →+* B)
    (hφ : Continuous φ) (ψ : B →+* c.model P) (hψ : Continuous ψ)
    (he : ψ.comp φ = c.ι P) :
    ∃ (f : c.model P →+* (c.push φ).model Q)
      (g : (c.push φ).model Q →+* c.model P),
      Continuous f ∧ Continuous g ∧ f.comp (c.ι P) = ((c.push φ).ι Q).comp φ ∧
      g.comp ((c.push φ).ι Q) = ψ ∧ g.comp f = RingHom.id _ := by
  let d := c.push φ
  have hu : IsUnit (((d.ι Q).comp φ) c.den) := d.isUnit_ι Q
  have hb (x : A) (hx : x ∈ c.nums) :
      IsPowerBounded (((d.ι Q).comp φ) x * ↑hu.unit⁻¹) :=
    d.isPowerBounded_fraction Q _ ((c.mem_push_nums φ _).mpr ⟨x, hx, rfl⟩)
  obtain ⟨f, hf, hfι⟩ := c.extend P _ ((d.continuous_ι Q).comp hφ) hu hb
  have hu' : IsUnit (ψ d.den) := by
    change IsUnit (ψ.comp φ c.den)
    rw [he]
    exact c.isUnit_ι P
  have hb' (x : B) (hx : x ∈ d.nums) : IsPowerBounded (ψ x * ↑hu'.unit⁻¹) := by
    obtain ⟨a, ha, rfl⟩ := (c.mem_push_nums φ _).mp hx
    have hu'' : IsUnit (ψ.comp φ c.den) := hu'
    change IsPowerBounded (ψ.comp φ a * ↑hu''.unit⁻¹)
    revert hu''
    rw [he]
    exact fun _ ↦ c.isPowerBounded_fraction P _ ha
  obtain ⟨g, hg, hgι⟩ := d.extend Q _ hψ hu' hb'
  refine ⟨f, g, hf, hg, hfι, hgι, c.eq_id P _ (hg.comp hf) ?_⟩
  rw [RingHom.comp_assoc, hfι, ← RingHom.comp_assoc, hgι, he]

/-- When elements coming from A after clearing denominators are dense in B,
the comparison gives a topological ring isomorphism. Taking n = 0 covers
the case of a surjective degree-zero projection. -/
theorem equiv_of_factor (Q : PairOfDefinition B) (φ : A →+* B)
    (hφ : Continuous φ) (ψ : B →+* c.model P) (hψ : Continuous ψ)
    (he : ψ.comp φ = c.ι P)
    (hd : Dense {y : B | ∃ (n : ℕ) (x : A), φ c.den ^ n * y = φ x}) :
    ∃ e : c.model P ≃+* (c.push φ).model Q, Continuous e ∧ Continuous e.symm ∧
      e.toRingHom.comp (c.ι P) = ((c.push φ).ι Q).comp φ := by
  obtain ⟨f, g, hf, hg, hfι, hgι, hgf⟩ := c.retract_of_factor P Q φ hφ ψ hψ he
  let d := c.push φ
  have hfg : f.comp g = RingHom.id _ := by
    apply d.eq_id Q _ (hf.comp hg)
    rw [RingHom.comp_assoc, hgι]
    apply RingHom.ext
    intro y
    refine closure_minimal ?_ (isClosed_eq (hf.comp hψ) (d.continuous_ι Q)) (hd y)
    rintro z ⟨n, x, hx⟩
    have hfix (a : A) : f (ψ (φ a)) = d.ι Q (φ a) :=
      (congrArg f (RingHom.congr_fun he a)).trans (RingHom.congr_fun hfι a)
    have h := congrArg (fun b ↦ f (ψ b)) hx
    simp only [map_mul, map_pow, hfix] at h
    have h' := congrArg (d.ι Q) hx
    rw [map_mul, map_pow] at h'
    exact ((d.isUnit_ι Q).pow n).mul_left_cancel (h.trans h'.symm)
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, hf, hg, hfι⟩

variable [IsTateRing A] [IsUniformAddGroup B] [IsTateRing B] [CompleteSpace B] [T2Space B]

/-- A perfect comparison ring suffices. Perfectness descends along the
retraction even if the reverse composite has not been computed. -/
theorem perfectoid_of_factor (p : ℕ) [Fact p.Prime] [CharP B p] [PerfectRing B p]
    (φ : A →+* B) (hφ : Continuous φ) (ψ : B →+* c.model P) (hψ : Continuous ψ)
    (he : ψ.comp φ = c.ι P) : c.Perfectoid P p := by
  change IsPerfectoidTateRing p (c.model P)
  rcases subsingleton_or_nontrivial (c.model P) with _ | _
  · exact isPerfectoidTateRing_of_subsingleton p _
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨f, g, _, _, _, _, hgf⟩ := c.retract_of_factor P Q φ hφ ψ hψ he
  let d := c.push φ
  have : PerfectRing (d.model Q) p := Q.perfectRing_completion_locTopology d.nums
    d.den (Localization.Away d.den) (d.hden Q) (CharP.cast_eq_zero B p)
  have : PerfectRing (c.model P) p := perfectRing_of_retract p f g hgf
  have : CharP (c.model P) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    simpa only [map_natCast, map_zero] using congrArg ψ (CharP.cast_eq_zero B p))
  exact IsPerfectoidTateRing.of_perfectRing

/-- For a degree-zero projection it is enough that the chart annihilate
each element minus its projected value. -/
theorem perfectoid_of_retraction (p : ℕ) [Fact p.Prime] [CharP B p] [PerfectRing B p]
    (φ : A →+* B) (hφ : Continuous φ) (j : B →+* A) (hj : Continuous j)
    (he : ∀ x : A, c.ι P (x - j (φ x)) = 0) : c.Perfectoid P p := by
  apply c.perfectoid_of_factor P p φ hφ ((c.ι P).comp j) ((c.continuous_ι P).comp hj)
  exact RingHom.ext fun x ↦ (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (he x))).symm

end RationalChart

end
end LocalPerfectoid.Sparse
