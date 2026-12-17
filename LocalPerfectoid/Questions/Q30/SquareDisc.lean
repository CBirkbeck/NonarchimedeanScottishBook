module

public import LocalPerfectoid.Questions.Q30.MonicPrime
public import Mathlib.Algebra.Polynomial.Lifts
public import LocalPerfectoid.Questions.Q30.ScalarSquare
public import LocalPerfectoid.Questions.Q30.DiscClosure

/-!
# The disc over the subring of squares

For a closed subring of the ordinary disc containing X and all squared
constants, the smaller disc and both comparison maps are canonical.
The norm on the smaller coefficient ring is the subspace norm.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc
open Patching Filter Topology

private theorem factor_through {U V W : Type*} [CommRing U] [CommRing V] [CommRing W]
    (e : V →+* W) (hi : Function.Injective e) (f : U →+* W)
    (h : ∀ x, f x ∈ e.range) : ∃ g : U →+* V, ∀ x, e (g x) = f x := by
  choose g hg using h
  refine ⟨{ toFun := g
            map_zero' := hi (by rw [hg,map_zero,map_zero])
            map_one' := hi (by rw [hg,map_one,map_one])
            map_add' := fun x y ↦ hi (by rw [hg,map_add,map_add,hg,hg])
            map_mul' := fun x y ↦ hi (by rw [hg,map_mul,map_mul,hg,hg]) },hg⟩

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CharP R 2]
  {A : Type} [CommRing A]

abbrev Squares (R : Type) [NormedCommRing R] [CharP R 2] := (frobenius R 2).range

def fromSquares (R : Type) [NormedCommRing R] [IsUltrametricDist R] [CharP R 2] :
    Series (Squares R) →+* Series R :=
  Restricted.map 1 (Squares R).subtype continuous_subtypeVal

theorem fromSquares_injective : Function.Injective (fromSquares R) := by
  intro x y h
  exact ext fun n ↦ Subtype.ext (congrArg (entry n) h)

theorem square_range (x : Series R) : x^2 ∈ (fromSquares R).range := by
  have h (i) : Restricted.entry (x^2) i ∈ Squares R := by
    rw [Restricted.entry,Subring.coe_pow,← MvPowerSeries.map_frobenius_expand 2 (by decide),
      MvPowerSeries.coeff_map]
    exact ⟨_,rfl⟩
  let v i : Squares R := ⟨_,h i⟩
  have ht : Tendsto v cofinite (𝓝 0) :=
    tendsto_subtype_rng.mpr (Restricted.null (x^2))
  exact ⟨Restricted.ofCoeff v ht,Restricted.ext fun _ ↦ rfl⟩

variable (e : A →+* Series R) (he : Function.Injective e)
  (hclosed : IsClosed (e.range : Set (Series R))) (hx : X ∈ e.range)
  (hs : ∀ x : R, C (x^2) ∈ e.range)

include hclosed hx hs in
theorem scalar_mem (x : Series (Squares R)) : fromSquares R x ∈ e.range := by
  apply mem_of_entries e.range hclosed hx
  intro k
  change C (entry k x).val ∈ e.range
  obtain ⟨z,hz⟩ := (entry k x).property
  rw [← hz]
  exact hs z

include he hclosed hx hs in
theorem disc_maps :
    ∃ (j : Series (Squares R) →+* A) (q : A →+* Series (Squares R)),
      (∀ x, e (j x) = fromSquares R x) ∧ ∀ x, j (q x) = x^2 := by
  have : CharP (Series R) 2 := charP_of_injective_ringHom (f := C (R := R))
    (fun x y h ↦ by simpa using congrArg (entry 0) h) 2
  obtain ⟨j,hj⟩ := factor_through e he _ (scalar_mem e hclosed hx hs)
  obtain ⟨q,hq⟩ := factor_through (fromSquares R) fromSquares_injective
    ((frobenius (Series R) 2).comp e) (fun x ↦ square_range (e x))
  refine ⟨j,q,hj,fun x ↦ he ?_⟩
  rw [hj,hq,map_pow]
  rfl

variable [CompleteSpace R] [NormOneClass R] [IsDomain R] [IsDomain A]

include he hclosed hx hs in
theorem noetherian_square_disc
    (hn : ∀ x : R, ‖x^2‖ = ‖x‖^2)
    (hscalar : ∀ (c : R) (d : A), c ≠ 0 → e d = C (c^2) →
      IsNoetherianRing (A ⧸ Ideal.span {d}))
    (hcan : ∀ u x : A, entry 0 (e u) ≠ 0 → e u ∣ e x → u ∣ x)
    (hz : ∀ I : Ideal A, (∀ x, x ∈ I ↔ entry 0 (e x) = 0) → I.FG)
    {P : Polynomial (Squares R)} (hP : IntegralMonic P) {g : A}
    (hg : e g = fromSquares R (poly P)) : IsNoetherianRing (A ⧸ Ideal.span {g}) := by
  let : CompleteSpace (Squares R) := (isClosed_squares hn).completeSpace_coe
  obtain ⟨j,q,hj,hq⟩ := disc_maps e he hclosed hx hs
  rw [he (hg.trans (hj _).symm)]
  apply QuadraticFactor.noetherian_monic (Squares R).subtype Subtype.val_injective
    (fun _ ↦ le_rfl) continuous_subtypeVal e he j hj q hq _ hcan hz hP
  intro c hc
  obtain ⟨v,hv⟩ := c.property
  apply hscalar v
  · intro h
    apply hc
    exact Subtype.ext (hv.symm.trans (by rw [h,map_zero]; rfl))
  rw [hj]
  apply ext
  intro n
  change (entry n (poly (Polynomial.C c))).val = _
  rw [entry_poly,Polynomial.coeff_C,entry_C]
  split
  · exact hv.symm
  · rfl

include he hclosed hx hs in
theorem quotient_of_square_coefficients
    (hn : ∀ x : R, ‖x^2‖ = ‖x‖^2)
    (hscalar : ∀ (c : R) (d : A), c ≠ 0 → e d = C (c^2) →
      IsNoetherianRing (A ⧸ Ideal.span {d}))
    (hcan : ∀ u x : A, entry 0 (e u) ≠ 0 → e u ∣ e x → u ∣ x)
    (hz : ∀ I : Ideal A, (∀ x, x ∈ I ↔ entry 0 (e x) = 0) → I.FG)
    {P : Polynomial R} (hP : IntegralMonic P) (hp : ∀ k, ∃ a, P.coeff k = a^2) :
    ∃ g : A, e g = poly P ∧ IsNoetherianRing (A ⧸ Ideal.span {g}) := by
  let ι := (Squares R).subtype
  have hl : P ∈ Polynomial.lifts ι := by
    apply (Polynomial.lifts_iff_coeff_lifts P).mpr
    intro k
    obtain ⟨a,ha⟩ := hp k
    exact ⟨⟨P.coeff k,⟨a,ha.symm⟩⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := (Polynomial.lifts_iff_set_range P).mp hl
  have hm : IntegralMonic Q := by
    rw [← hQ] at hP
    refine ⟨Polynomial.monic_of_injective (f := ι) Subtype.val_injective hP.monic,fun i ↦ ?_⟩
    have h := hP.bound i
    rw [Polynomial.coeff_map] at h
    exact h
  have heq : fromSquares R (poly Q) = poly P := by
    rw [← hQ]
    apply ext
    intro n
    change ι (entry n (poly Q)) = _
    rw [entry_poly,entry_poly,Polynomial.coeff_map]
  obtain ⟨g,hg⟩ := scalar_mem e hclosed hx hs (poly Q)
  exact ⟨g,hg.trans heq,noetherian_square_disc e he hclosed hx hs hn hscalar hcan hz hm hg⟩

end ScottishThirty.Disc
end
