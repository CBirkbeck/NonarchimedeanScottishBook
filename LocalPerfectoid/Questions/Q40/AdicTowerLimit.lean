module

public import LocalPerfectoid.Shared.AdicTowerGap
import Mathlib.Tactic.Ring

/-!
# No dense chart above the origin

We use the positive Gauss distance of U to B at a contracted Gauss point.
Every perfect test chart solves T y = TU, which violates the resulting bound.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section

open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open Classical Filter Topology TopologicalSpace Weight ScottishBook.Tower
open CategoryTheory TauCeti.Huber.PairOfDefinition

variable {p : ℕ} {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  [IsUltrametricDist F] [CompleteSpace F] (g : GaussMap K ℚ F) [Fact p.Prime]

local instance instTateLimit (p : ℕ) : IsTateRing (B g p) := tate g (Allowed p)
local instance completeLimit (p : ℕ) : CompleteSpace (B g p) :=
  (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe

theorem scale_gap (hp : Odd p) (P : Powers K p) (hP : ‖P.val 1‖ < 1) (n : ℕ) :
    let φ := scale g (atLevel P hP n)
    ∃ c : B g p, LowerBound (gaussPt g p).val (φ (T g p)) (φ (TU g p)) (φ c) ∧
      ¬ (gaussPt g p).val.toValuativeRel.vle (φ c) 0 := by
  have ho : IsOpen ((B g p : Set F)ᶜ) := isClosed_closure.isOpen_compl
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho _ (missing g hp)
  have hδb (a : B g p) : δ ≤ ‖(a : F) - g.X 1‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt fun h => hball (Metric.mem_ball.mpr h) a.property
  let w := atLevel P hP n
  let d := g.C (w.wt 3) * g.X 2
  have h3 : Allowed p 3 := by simpa using allowed_nat p 3 (by decide)
  have hn : w.wt 3 ≠ 0 := by simpa [w,atLevel,h3] using pow_ne_zero n (P.ne_zero h3.1)
  have hn' : g.C (w.wt 3) ≠ 0 := (map_ne_zero_iff _ g.C.injective).mpr hn
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (mul_ne_zero hn' (norm_ne_zero_iff.mp (by simp)))
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hP).eventually
    (gt_mem_nhds (mul_pos hd hδ))).exists
  refine ⟨scalar g p (P.val 1 ^ m),?_,?_⟩
  · intro b
    rw [gaussPt_le,scale_scalar,norm_scalar,norm_pow]
    let a := scalar g p (w.wt 3)⁻¹ * scalar g p (w.wt 2) * b
    have he : (scale g w (T g p) : F) * (b:F) - (scale g w (TU g p) : F) =
        d * ((a : F) - g.X 1) := by
      rw [scale_T,scale_TU,show g.X 3 = g.X 2 * g.X 1 from TU_eq g p]
      simp only [d,a,Subring.coe_mul,scalar_val,map_inv₀,mul_sub]
      rw [show g.C (w.wt 3) * g.X 2 * ((g.C (w.wt 3))⁻¹ * g.C (w.wt 2) * (b:F)) =
        g.C (w.wt 3) * (g.C (w.wt 3))⁻¹ * (g.C (w.wt 2) * g.X 2 * (b:F)) by ring,
        mul_inv_cancel₀ hn',one_mul,mul_assoc (g.C (w.wt 3))]
    change _ ≤ ‖(scale g w (T g p) : F) * (b:F) - (scale g w (TU g p) : F)‖
    rw [he,norm_mul]
    exact le_trans (le_of_lt hm) (mul_le_mul_of_nonneg_left (hδb a) hd.le)
  · rw [gaussPt_le,scale_scalar,norm_zero,norm_scalar,norm_le_zero_iff]
    exact pow_ne_zero _ (P.ne_zero (by simpa using InGrid.of_nat p 1))

omit [IsUltrametricDist F] [CompleteSpace F] in
theorem solve_T {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] (f : B g p →+* R) :
    ∃ y, f (T g p) * y = f (TU g p) := by
  let up : B g p := ⟨g.X p, disc_X g (allowed_nat p p (Fact.out : p.Prime).one_lt)⟩
  have h : TU g p ^ p = T g p ^ p * up := by
    apply Subtype.ext
    change (TU g p : F) ^ p = (g.X 2)^p * g.X p
    rw [TU_eq, mul_pow, X_pow g 1, mul_one]
  obtain ⟨y, hy⟩ := surjective_frobenius R p (f up)
  refine ⟨y,(frobeniusEquiv R p).injective ?_⟩
  change (_ * y)^p = _ ^ p
  rw [mul_pow, ← map_pow, ← map_pow, h, map_mul]
  rw [frobenius_def] at hy
  rw [hy]

variable [CharP K p] [PerfectRing K p]
    {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [CompleteSpace R] [T0Space R] {Q : PairOfDefinition R} {Rp : Subring R}
    (hR : ∀ ⦃r : R⦄, r ∈ Rp → IsPowerBounded r) (hQ : Q.ringOfDefinition ≤ Rp)
    {P : PairOfDefinition (B g p)}
    (hA : ∀ ⦃a : B g p⦄, a ∈ plus g p → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ plus g p)

theorem no_density_at_zero [CharP R p] [PerfectRing R p] (hp : Odd p)
    (f : chart Q Rp hR hQ ⟶ chart P (plus g p) hA hP)
    (ho : IsOpenMap f.base) (h0 : ∃ x, f.base x = zeroPt g p) :
    ¬ Dense (fromOpens hA hP hR hQ f) := by
  let U : Opens ↥(spa (plus g p)) := ⟨Set.range f.base, ho.isOpen_range⟩
  obtain ⟨q,hq,hx,hsub⟩ := exists_presentation_mem_spaBasicOpen_le P (U := U)
    (show zeroPt g p ∈ U from h0)
  obtain ⟨π,hπ,hlt⟩ := NormedField.exists_norm_lt_one K
  let W := Powers.ofPerfect p (norm_pos_iff.mp hπ)
  have hW : ‖W.val 1‖ < 1 := by simpa only [W,Powers.ofPerfect_one] using hlt
  obtain ⟨n,hn⟩ := (contracts_basic g W hW hx).exists
  obtain ⟨c,hc,hc0⟩ := scale_gap g hp W hW n
  exact no_density hA hP hR hQ f q hq (fun _ hz => hsub hz) (scale g (atLevel W hW n))
    (continuous_scale _ _) (scale_plus _ _) hn (gaussPt g p) (T g p) (TU g p) c hc hc0 (solve_T g _)

end
end LocalPerfectoid.Fibres
