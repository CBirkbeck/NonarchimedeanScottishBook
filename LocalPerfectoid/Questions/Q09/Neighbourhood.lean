module

public import LocalPerfectoid.Questions.Q09.LocalSteps
public import LocalPerfectoid.Questions.Q09.FibreRelation
public import LocalPerfectoid.Questions.Q09.Normalization

/-! # Local regularity of the graph equations of a finite étale algebra

On a single rational neighbourhood of any base point every successive
graph equation is strict and the quotients are uniform. The statement
holds for every complete Hausdorff uniform Tate algebra realizing the
rational bounds, so it persists under further uniform restrictions.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T0Space B] [IsUniform B]

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A] in
private theorem scaled_coeff (F : A[X]) (w : A) (i : ℕ) :
    (F.comp (C w * X)).coeff i = w ^ i * F.coeff i := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, hf, hg, coeff_add, mul_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst m; rw [mul_comm]
    rw [mul_zero]

omit [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T0Space B] [IsUniform B]
  [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] in
private theorem simple_of_cleared (φ : R →+* B) (P : PairOfDefinition A) (U : P.Presentation)
    (hs : IsUnit (φ (algebraMap A R U.den)))
    (hr : ∀ a ∈ U.num, IsPowerBounded (φ (algebraMap A R a) * (↑hs.unit⁻¹ : B)))
    (w : A) (hw : IsUnit (φ (algebraMap A R w)))
    (G : A[X]) {k : ℕ}
    (h : ∃ a : A, a * (G.comp (C w * X)).coeff k = U.den ∧
      ∀ j, a * (G.comp (C w * X)).coeff j ∈ U.num)
    (z : R) (hz : aeval z G = 0) (hd : IsUnit (φ (aeval z G.derivative)))
    (b : B) (hb : φ (algebraMap A R w) * b = φ z) : Simple b := by
  let ρ := φ.comp (algebraMap A R)
  have e (F : A[X]) : (F.map ρ).eval (φ z) = φ (aeval z F) := by
    rw [aeval_def, ← eval_map, ← eval_map_apply, map_map]
  have h1 : ((G.comp (C w * X)).map ρ).eval b = 0 := by
    rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, eval_comp, eval_C_mul, eval_X,
      show ρ w * b = _ from hb, e, hz, map_zero]
  have h2 : IsUnit (((G.comp (C w * X)).map ρ).derivative.eval b) := by
    rw [derivative_map, derivative_comp, derivative_C_mul_X, Polynomial.map_mul,
      Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, eval_C_mul, eval_comp, eval_C_mul,
      eval_X,
      show ρ w * b = _ from hb, e]
    exact hw.mul hd
  obtain ⟨H, hh, hk, he, hd'⟩ := normalize ρ U hs hr _ h b h1 h2
  exact ⟨H, k, hh, hk, he, hd'⟩

/-- Local strictness and uniformity of the original graph equations after
including the extra numerator q. The algebra need not be free or split. -/
theorem etale_neighbourhood [Module.Finite A R] [Algebra.Etale A R]
    (hc : Continuous (algebraMap A R)) (P : PairOfDefinition A)
    {Ap : Subring A} (x : spa Ap) {q : A} (hq : IsUnit q) (g : R) (fs : List R) :
    ∃ U : P.Presentation, x.val ∈ rationalSubset Ap U.num U.den ∧
      Ideal.span (U.num : Set A) = ⊤ ∧
      ∀ (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
        [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T0Space B] [IsUniform B]
        (φ : R →+* B), Continuous φ → ∀ hs : IsUnit (φ (algebraMap A R U.den)),
        (∀ a ∈ U.num, IsPowerBounded (φ (algebraMap A R a) * (↑hs.unit⁻¹ : B))) →
          Steps g (algebraMap A R q :: fs) φ := by
  classical
  let p := x.val.valuation.supp
  obtain ⟨δ, u, hδ, hu, w, hw, z, hz, h⟩ := Perturb.spread_fibre p hc hq g fs.get
  let I := Option (Fin fs.length)
  let b : I → R := fun i ↦ i.elim (algebraMap A R q * z)
    (fun j ↦ fs.get j * z + algebraMap A R w * u)
  have hh (i : I) : ∃ F : A[X], F.leadingCoeff ∉ p ∧ aeval (b i) F = 0 ∧
      ∃ d ∉ p, ∃ y : R, aeval (b i) F.derivative * y = algebraMap A R d := by
    obtain ⟨F, _, hf, he, hc⟩ := h i
    exact ⟨F, hf, he, hc⟩
  choose F hf he haux using hh
  choose d hd hy using haux
  choose y hy' using hy
  let G := fun i ↦ (F i).comp (C w * X)
  have hw' : x.val.valuation w ≠ 0 := mt (x.val.valuation.mem_supp_iff w).mpr hw
  have hne (i : I) : ∃ j, x.val.valuation ((G i).coeff j) ≠ 0 := by
    refine ⟨(F i).natDegree, ?_⟩
    unfold G
    rw [scaled_coeff, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hw') (mt (x.val.valuation.mem_supp_iff _).mpr (hf i))
  have hprod : x.val.valuation (w * ∏ i, d i) ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero hw' (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mt (x.val.valuation.mem_supp_iff _).mpr (hd i))
  obtain ⟨U, k, hx, ht, hdiv, hk⟩ := neighbourhood x G P hne hprod
  refine ⟨U, hx, ht, ?_⟩
  intro B _ _ _ _ _ _ _ _ φ hφ hs hr
  let ψ := φ.comp (algebraMap A R)
  have hv (a : A) (ha : a ∣ w * ∏ i, d i) : IsUnit (ψ a) :=
    isUnit_of_dvd_unit (map_dvd ψ (ha.trans hdiv)) hs
  have hwB := hv w (dvd_mul_right _ _)
  have hdB (i : I) : IsUnit (ψ (d i)) :=
    hv _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) _)
  have hb (i : I) (r : B) (hr' : ψ w * r = φ (b i)) : Simple r := by
    have hder : IsUnit (φ (aeval (b i) (F i).derivative)) :=
      isUnit_of_mul_isUnit_left (y := φ (y i)) (by rw [← map_mul, hy']; exact hdB i)
    exact simple_of_cleared φ P U hs hr w hwB (F i) (hk i) _ (he i) hder r hr'
  let v := φ g + φ (algebraMap A R q) * φ δ
  have hvz : v * φ z = ψ w := by
    unfold v
    rw [← map_mul, ← map_add, ← map_mul, hz]; rfl
  have hunit : IsUnit v := isUnit_of_mul_isUnit_left (y := φ z) (hvz.symm ▸ hwB)
  let a := (↑hunit.unit⁻¹ : B)
  have ha : ψ w * a = φ z := by
    rw [← hvz, mul_right_comm, hunit.mul_val_inv, one_mul]
  refine graph_steps g (algebraMap A R q) fs φ (φ δ) (φ u) (hδ.map hφ) hunit
    (IsPowerBounded.of_isTopologicallyNilpotent (hu.map hφ)) ?_ ?_
  · refine ⟨ψ q * a, ?_, hb none _ ?_⟩
    · change ψ q * a * v = ψ q
      rw [mul_assoc, hunit.val_inv_mul, mul_one]
    change ψ w * (ψ q * a) = φ (algebraMap A R q * z)
    rw [mul_left_comm, ha, map_mul]; rfl
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
  refine ⟨φ (fs.get i) * a + φ u, ?_, hb (some i) _ ?_⟩
  · change (_ + φ u - φ u) * v = _
    rw [add_sub_cancel_right, mul_assoc, hunit.val_inv_mul, mul_one]
  change ψ w * (_ + _) = φ (fs.get i * z + algebraMap A R w * u)
  rw [mul_add, mul_left_comm (ψ w) (φ _), ha, map_add, map_mul, map_mul]
  rfl

end ScottishNine.Branch
end
