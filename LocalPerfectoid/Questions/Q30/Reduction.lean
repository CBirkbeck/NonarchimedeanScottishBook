module

public import LocalPerfectoid.Questions.Q30.Constants
public import LocalPerfectoid.Questions.Q30.Restricted
public import LocalPerfectoid.Questions.Q30.Packet
public import LocalPerfectoid.Questions.Q30.Distinguished

/-! # Local Weierstrass reduction on the graph near an irrational radius -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus

open Graph Radii Patching.Restricted TauCeti.Huber MvPowerSeries Filter Topology

variable {F : Type} [Field F] {l r u v t : ℝ} {n : ℕ}

abbrev seriesRes (F : Type) [Field F] (n : ℕ) (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r)
    (hb : u < b) :=
  Patching.Restricted.map n (restrict (F := F) hu h hv hb)
    (compatible hu h hv hb).continuous

theorem seriesRes_self (h : l ≤ r) (hb : l < b) (f : Series n ↥(piece F h hb)) :
    seriesRes F n le_rfl h le_rfl hb f = f :=
  Patching.Restricted.ext fun _ ↦ restrict_self h hb _

theorem seriesRes_twice {L T : ℝ} (hl : L ≤ l) (hlr : l ≤ r) (hr : r ≤ T)
    (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hb : u < b)
    (f : Series n ↥(piece F (hl.trans (hlr.trans hr)) ((hl.trans hu).trans_lt hb))) :
    seriesRes F n hu huv hv hb (seriesRes F n hl hlr hr (hu.trans_lt hb) f) =
      seriesRes F n (hl.trans hu) huv (hv.trans hr) hb f :=
  Patching.Restricted.ext fun _ ↦ restrict_twice hl hlr hr hu huv hv hb _

def scalarEntry {h : l ≤ r} {hb : l < b} (f : Series n ↥(piece F h hb))
    (i : Fin n →₀ ℕ) : SectionRing F l r :=
  Ambient.coeff (entry f i).val ∅

theorem scalarEntry_null {h : l ≤ r} {hb : l < b} (f : Series n ↥(piece F h hb)) :
    Tendsto (scalarEntry f) cofinite (𝓝 0) := by
  have ht := ((Interval.emptyCoeff_cont _ _).tendsto 0).comp (Patching.Restricted.null f)
  rw [map_zero] at ht
  exact ht

variable (p : ℕ) [Fact p.Prime] [CharP F p]

include p in
/-- The conclusion holds on every sufficiently small closed subinterval,
with the induction hypothesis only on that subinterval. -/
theorem near_irrational {h : l ≤ r} {hlb : l < b}
    (f : Series (n + 1) ↥(piece F h hlb)) (hf : ∃ i, scalarEntry f i ≠ 0)
    (hl : l ≤ t) (hr : t ≤ r) (hi : Irrational t) :
    ∃ d e : ℝ, t ∈ Set.Ioo d e ∧
      ∀ {u v : ℝ} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hub : u < b),
      Set.Icc u v ⊆ Set.Ioo d e → IsNoetherianRing (Series n ↥(piece F huv hub)) →
      IsNoetherianRing (Series (n + 1) ↥(piece F huv hub) ⧸
        Ideal.span {seriesRes F (n + 1) hu huv hv hub f}) := by
  obtain ⟨m, a, d, e, ht, ⟨i, hai⟩, hsmall⟩ := normalize_family hl hr hi _ (scalarEntry_null f) hf
  refine ⟨d, e, ht, ?_⟩
  intro u v hu huv hv hub hs hn
  have := piece_char (F := F) huv hub p
  let z := graphMonomial (F := F) huv hub m
  let g := seriesRes F (n + 1) hu huv hv hub f
  have he (j : Fin (n + 1) →₀ ℕ) :
      ‖z ^ p * (coeff j g.val) ^ p - constants huv hub p (a j)‖ < 1 := by
    rw [← mul_pow]
    apply frobenius_estimate
    rw [Interval.coeff_empty_mul]
    exact hsmall hu huv hv hs j
  refine Weierstrass.noetherian_of_pow p (norm_constants huv hub p) g (z ^ p)
    (fun j ↦ ⟨a j, he j⟩) ⟨i, ?_⟩
  have hc := norm_constants huv hub p (a i) hai
  have he' := he i
  rw [sub_eq_add_neg] at he'
  have he'' : ‖ - constants huv hub p (a i)‖ = 1 := (norm_neg _).trans hc
  exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max
    ((he'.trans_eq he''.symm).trans_le (le_max_right _ _))).trans he''

end ScottishThirty.Annulus
end
