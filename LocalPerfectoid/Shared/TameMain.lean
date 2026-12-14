module

public import LocalPerfectoid.Shared.TameIndex
public import LocalPerfectoid.Shared.TameBasis
public import LocalPerfectoid.Shared.TameConcrete
public import LocalPerfectoid.Shared.TameDescent
public import LocalPerfectoid.Shared.TameEmbed
public import LocalPerfectoid.Shared.TameEscape
public import LocalPerfectoid.Shared.TameImage
public import LocalPerfectoid.Shared.TameRecover
public import LocalPerfectoid.Shared.TameSeparate
public import LocalPerfectoid.Shared.TameSeries
public import LocalPerfectoid.Shared.TameTrivial
public import LocalPerfectoid.Shared.TameAbstract

@[expose] public section

/-! # Scottish Book 23 and 36 -/

open Polynomial Filter Topology

namespace ScottishBookTame
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]
variable (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})

include ht ht' hd in
theorem sparse_automorphism :
    ∃ f : K ≃+* K, Isometry f ∧ ¬ IsAlgebraic (tame p t) (f t) ∧
      ∃ s : ℕ → K, s 0 = t ∧
        (∀ n, (s (n+1) - s n) ^ (p^(n+1)) = t ^ (4^(n+1) * p^(n+1) + 1)) ∧
        Tendsto s atTop (𝓝 (f t)) := by
  obtain ⟨x, s, hzero, hs, hlim, hn, hx⟩ := exists_series p t ht ht'
  obtain ⟨f, hf, hfx⟩ := exists_substitution p t x ht ht' hx hd
  have hc : IsClosed (f.fieldRange : Set K) := hf.isClosedEmbedding.isClosed_range
  have := range_algClosed f
  have hmem : x ∈ f.fieldRange := ⟨t, hfx⟩
  have hsur := surj_of_generator t hd f hc
    (recover_parameter p t s hzero hs ht ht' x hn f.fieldRange hc hmem)
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, hsur⟩, hf, ?_, s, hzero, hs, ?_⟩
  · change ¬ IsAlgebraic (tame p t) (f t)
    rw [hfx]
    exact escape p t s hzero hs ht x hlim hn _ (mem_tame p t) (tame_closed p t)
      fun _ hz => tame_norm_ne p t ht ht' hz
  · change Tendsto s atTop (𝓝 (f t))
    rwa [hfx]

include ht ht' in
/-- If a closed algebraically closed subfield contains a nonconstant element
algebraic over the completed tame field, it recovers the parameter. -/
theorem recover_from_tame (H : Subfield K) [IsAlgClosed H] (hc : IsClosed (H : Set K))
    (x : K) (hxH : x ∈ H) (hx : 0 < ‖x‖) (hx' : ‖x‖ < 1)
    (ha : IsAlgebraic (tame p t) x) : t ∈ H := by
  by_contra h
  obtain ⟨F, hHF, hEF, hsep⟩ := exists_obstruction p H hc t ht ht' h
  have hp : ∀ n : ℕ, ∃ z : F, (z : K) ^ (p ^ n) = x := by
    intro n
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨x, hxH⟩ : H)
      (Nat.pow_pos (Fact.out : p.Prime).pos : 0 < p ^ n)
    refine ⟨⟨b, hHF b.property⟩, ?_⟩
    simpa using congrArg H.subtype hb
  exact tame_trivial p t ht ht' (tame p t) (fun _ => norm_tame_zpow p t ht ht') x ha
    (minpoly_coeff_descent p _ ⟨t, mem_tame p t⟩ (tame_basis p t ht ht') F hEF
      (fun b => hsep b b.property) x ha hp) hx hx'

include ht ht' hd in
theorem tame_sufficient (f : K →+* K) (hf : Continuous f)
    (ha : IsAlgebraic (tame p t) (f t)) : Function.Surjective f := by
  have := range_algClosed f
  have hc := fieldRange_closed f hf ht ht'
  exact surj_of_generator t hd f hc (recover_from_tame p t ht ht' _ hc (f t)
    (f.mem_fieldRange_self t) (image_norm_pos f ht) (image_norm_lt_one f hf ht') ha)

end ScottishBookTame

namespace LocalPerfectoid.ScottishBook
open ScottishBookTame
open scoped ScottishBookTame.Model
open ScottishBookTame.Model (K t completedTame)

variable (p : ℕ) [Fact p.Prime]

/-- Problem 23. The sparse substitution gives an isometric automorphism
whose value at the parameter is transcendental over the completed tame field. -/
theorem problem23 :
    ∃ f : K p ≃+* K p, Isometry f ∧ ¬ IsAlgebraic (completedTame p) (f (t p)) ∧
      ∃ s : ℕ → K p, s 0 = t p ∧
        (∀ n, (s (n+1) - s n) ^ (p^(n+1)) = (t p) ^ (4^(n+1) * p^(n+1) + 1)) ∧
        Tendsto s atTop (𝓝 (f (t p))) := by
  rw [← Model.tame_eq]
  exact sparse_automorphism p (t p) (Model.t_pos p) (Model.t_lt p) (Model.dense p)

/-- The literal negative answer to Problem 23. Over a field integrality
is equivalent to algebraicity. -/
theorem problem23_endomorphism :
    ∃ f : K p →+* K p, Continuous f ∧ ¬ IsIntegral (completedTame p) (f (t p)) ∧
      Function.Surjective f := by
  obtain ⟨f, hf, ha, _⟩ := problem23 p
  exact ⟨f.toRingHom, hf.continuous, fun h => ha h.isAlgebraic, f.surjective⟩

/-- Problem 36. Tame algebraicity suffices in the continuous case.
Problem 23 proves that it is unnecessary. -/
theorem problem36 (f : K p →+* K p) (hf : Continuous f)
    (ha : IsAlgebraic (completedTame p) (f (t p))) : Function.Bijective f := by
  rw [← Model.tame_eq] at ha
  exact ⟨f.injective, tame_sufficient p (t p) (Model.t_pos p) (Model.t_lt p) (Model.dense p)
    f hf ha⟩

/-- A condition involving only the original parameter and its image. The
positive-index Taylor term detects a root inside any given open ball. -/
theorem problem36_criterion (f : K p →+* K p) (hf : Continuous f) :
    Function.Bijective f ↔
      ∀ r : ℝ, 0 < r →
        let E := Subfield.closure ({f (t p)} : Set (K p))
        ∃ P : (↥E)[X], P ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
          ‖aeval (t p) P‖ < ‖(taylor (t p) (P.map (algebraMap E (K p)))).coeff n‖ * r ^ n := by
  rw [Function.Bijective, and_iff_right f.injective,
    surjective_iff_mem_closure_alg f hf (Model.t_pos p) (Model.t_lt p) (Model.dense p)]
  exact mem_closed_algebraic_iff _ _

/-- Without continuity, even fixing the parameter is insufficient. -/
theorem problem36_abstract :
    ∃ f : K p →+* K p, f (t p) = t p ∧ IsAlgebraic (completedTame p) (f (t p)) ∧
      ¬ Function.Surjective f ∧ ¬ Continuous f := by
  obtain ⟨f, hft, hs⟩ := exists_nonsurjective_fixing (t p) (Model.t_pos p) (Model.t_lt p)
  have ha : IsAlgebraic (completedTame p) (f (t p)) := by
    rw [hft, ← Model.tame_eq]
    exact isAlgebraic_algebraMap (⟨t p, mem_tame p _⟩ : tame p (t p))
  exact ⟨f, hft, ha, hs, fun hc => hs (problem36 p f hc ha).2⟩

end LocalPerfectoid.ScottishBook
