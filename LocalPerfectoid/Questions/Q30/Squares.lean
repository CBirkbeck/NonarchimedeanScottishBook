module

public import LocalPerfectoid.Questions.Q30.SupportX
public import Mathlib.Algebra.CharP.Two
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
import LocalPerfectoid.Questions.Q30.Specialization

/-!
# The square map and the two spectra of the horizontal ring

In characteristic two both derivations of an ambient square vanish as
formal series. Squaring therefore defines a reverse map to the horizontal
ring. Its composites with the inclusion are the two Frobenius maps. This
identifies prime spectra and the underlying topological spaces of adic
spectra, without any assertion identifying structure sheaves.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Deformation
open Annulus Radii Disc

variable {F : Type} [Field F] [CharP F 2]

theorem ambient_char_two (F : Type) [Field F] [CharP F 2] : CharP (ambient F) 2 := by
  have : Nontrivial (Base F) := NormOneClass.nontrivial
  let : CharP (Base F) 2 := charP_of_injective_ringHom (c (k := Residue F) a b).injective 2
  have hc : Function.Injective (Disc.C (R := Base F)) := by
    intro x y h
    simpa using congrArg (entry 0) h
  exact charP_of_injective_ringHom hc 2

private theorem translate_square (i : ℕ) (D : Base F →+ Fibre F (s i))
    (hD : ∀ x y, D (x*y) = restrictS i x * D y + D x * restrictS i y)
    (x : ambient F) : translate D (fun n ↦ entry n (x ^ 2)) = 0 := by
  have : Nontrivial (Fibre F (s i)) := NormOneClass.nontrivial
  let : CharP (Fibre F (s i)) 2 :=
    charP_of_injective_ringHom (c (k := Residue F) (s i) (s i)).injective 2
  rw [sq, translate_mul (restrictS i) D hD (fun n ↦ entry n x) (fun n ↦ entry n x) _
    (fun n ↦ entry_mul n x x), mul_comm, CharTwo.add_self_eq_zero]

variable (w : Weights F) (hw : ∀ i u, ‖w i u‖ ≤ 1)

/-- Every square in the ambient annulus with a disc variable is horizontal. -/
theorem square_mem (x : ambient F) : x ^ 2 ∈ horizontal w hw := by
  intro i
  have h : Along (partialS i) (act w hw i) (restrictS i π) (fun n ↦ entry n (x^2)) := by
    rw [along_iff, translate_square i (partialS i) (derive_rule _ _ _ _) x,
      translate_square i (act w hw i) (derive_rule _ _ _ _) x, mul_zero, zero_mul]
  exact ⟨(partialB_zero_iff i _).mpr h.1, h⟩

/-- Frobenius with codomain restricted to the horizontal ring. -/
def squareMap : ambient F →+* Ring w hw :=
  let := ambient_char_two F
  (frobenius (ambient F) 2).codRestrict (horizontal w hw) (square_mem w hw)

theorem coe_squareMap (x : ambient F) : (squareMap w hw x).val = x ^ 2 := rfl

theorem squareMap_coe (x : Ring w hw) : squareMap w hw x.val = x ^ 2 :=
  Subtype.ext rfl

theorem squareMap_continuous : Continuous (squareMap w hw) :=
  (continuous_id.pow 2).subtype_mk (square_mem w hw)

theorem ambient_integral : Algebra.IsIntegral (Ring w hw) (ambient F) := by
  refine ⟨fun x ↦ IsIntegral.of_pow (by decide : 0 < 2) ?_⟩
  exact isIntegral_algebraMap (x := squareMap w hw x)

theorem prime_comap_square {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (h : ∀ x, g (f x) = x ^ 2) (P : PrimeSpectrum R) :
    PrimeSpectrum.comap f (PrimeSpectrum.comap g P) = P := by
  ext x
  change g (f x) ∈ P.asIdeal ↔ x ∈ P.asIdeal
  rw [h, P.isPrime.pow_mem_iff_mem 2 (by decide)]

/-- Contraction and inverse image along squaring are mutually inverse on primes. -/
def primeOrderIso : PrimeSpectrum (ambient F) ≃o PrimeSpectrum (Ring w hw) where
  toFun := PrimeSpectrum.comap (horizontal w hw).subtype
  invFun := PrimeSpectrum.comap (squareMap w hw)
  left_inv := prime_comap_square _ _ (coe_squareMap w hw)
  right_inv := prime_comap_square _ _ (squareMap_coe w hw)
  map_rel_iff' := by
    intro P Q
    constructor
    · intro h x hx
      apply (Q.isPrime.pow_mem_iff_mem 2 (by decide)).mp
      exact h (show squareMap w hw x ∈
        (PrimeSpectrum.comap (horizontal w hw).subtype P).asIdeal from
          (P.isPrime.pow_mem_iff_mem 2 (by decide)).mpr hx)
    · exact fun h ↦ Ideal.comap_mono h

def primeHomeomorph : PrimeSpectrum (ambient F) ≃ₜ PrimeSpectrum (Ring w hw) where
  toEquiv := (primeOrderIso w hw).toEquiv
  continuous_toFun := PrimeSpectrum.continuous_comap (horizontal w hw).subtype
  continuous_invFun := PrimeSpectrum.continuous_comap (squareMap w hw)

theorem ringKrullDim_eq :
    ringKrullDim (Ring w hw) = ringKrullDim (ambient F) :=
  Order.krullDim_eq_of_orderIso (primeOrderIso w hw).symm

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

/-- Composition with squaring does not change a valuation comparison.
This uses no rank assumption on the valuation. -/
theorem valuation_comap_square {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (h : ∀ x, g (f x) = x ^ 2) (v : Spv R) :
    comap f (comap g v) = v := by
  apply ValuationSpectrum.ext'
  intro x y
  rw [comap_vle, comap_vle, h, h, ← valuation_le_iff, ← valuation_le_iff, map_pow, map_pow]
  exact pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)

omit [CharP F 2] in
theorem horizontal_continuous : Continuous (horizontal w hw).subtype :=
  continuous_subtypeVal

/-- The homeomorphism induced by inclusion for compatible choices of plus rings. -/
def spaHomeomorphOfPlus (Aplus : Subring (ambient F)) (Bplus : Subring (Ring w hw))
    (hf : ∀ x ∈ Bplus, (horizontal w hw).subtype x ∈ Aplus)
    (hg : ∀ x ∈ Aplus, squareMap w hw x ∈ Bplus) : spa Aplus ≃ₜ spa Bplus where
  toFun := spaComap (horizontal w hw).subtype (horizontal_continuous w hw) Bplus Aplus hf
  invFun := spaComap (squareMap w hw) (squareMap_continuous w hw) Aplus Bplus hg
  left_inv v := by
    apply Subtype.ext
    rw [spaComap_val, spaComap_val]
    exact valuation_comap_square _ _ (coe_squareMap w hw) v.val
  right_inv v := by
    apply Subtype.ext
    rw [spaComap_val, spaComap_val]
    exact valuation_comap_square _ _ (squareMap_coe w hw) v.val
  continuous_toFun := continuous_spaComap _ _ _ _ _
  continuous_invFun := continuous_spaComap _ _ _ _ _

omit [CharP F 2] in
theorem ambient_tate (F : Type) [Field F] : IsTateRing (ambient F) := by
  refine IsTateRing.of_isUnit_norm_lt_one
    ((IsUnit.of_mul_eq_one πinv π_inv).map (Disc.C (R := Base F))) ?_
  rw [norm_C]
  exact pi_small _ _ _

/-- With the canonical power-bounded subrings this comparison is unconditional. -/
def spaHomeomorph :
    spa (powerBoundedSubring (ambient F)) ≃ₜ spa (powerBoundedSubring (Ring w hw)) := by
  let := ambient_tate F
  refine spaHomeomorphOfPlus w hw _ _ ?_ ?_
  · intro x hx
    apply mem_powerBoundedSubring.mpr
    exact (mem_powerBoundedSubring.mp hx).map_of_isTateRing
      (horizontal_continuous w hw).continuousAt
  · intro x hx
    apply mem_powerBoundedSubring.mpr
    exact (mem_powerBoundedSubring.mp hx).map_of_isTateRing
      (squareMap_continuous w hw).continuousAt

private theorem preimage_rational {R S : Type*} [CommRing R] [TopologicalSpace R]
    [CommRing S] [TopologicalSpace S] [DecidableEq S]
    (f : R →+* S) (hf : Continuous f) (A : Subring R) (B : Subring S)
    (h : ∀ x ∈ A, f x ∈ B) (T : Finset R) (d : R) :
    spaComap f hf A B h ⁻¹' (Subtype.val ⁻¹' rationalSubset A T d) =
      Subtype.val ⁻¹' rationalSubset B (T.image f) (f d) := by
  rw [spaComap_preimage_rationalSubset]
  have e : (fun x y : S ↦ Classical.propDecidable (x = y)) = (inferInstance : DecidableEq S) :=
    Subsingleton.elim _ _
  rw [e]

open scoped Classical in
/-- Pulling back a rational subset along the inclusion just includes its data. -/
theorem spaHomeomorph_preimage (T : Finset (Ring w hw)) (d : Ring w hw) :
    spaHomeomorph w hw ⁻¹'
      (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring (Ring w hw)) T d) =
    Subtype.val ⁻¹' rationalSubset (powerBoundedSubring (ambient F))
      (T.image (horizontal w hw).subtype) d.val :=
  preimage_rational (horizontal w hw).subtype (horizontal_continuous w hw)
    _ _ (fun _ hx ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp hx).map_of_isTateRing
        (horizontal_continuous w hw).continuousAt)) T d

open scoped Classical in
/-- Conversely an ambient rational subset is cut out horizontally by the
squares of the same numerators and denominator. -/
theorem spaHomeomorph_symm_preimage (T : Finset (ambient F)) (d : ambient F) :
    (spaHomeomorph w hw).symm ⁻¹'
      (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring (ambient F)) T d) =
    Subtype.val ⁻¹' rationalSubset (powerBoundedSubring (Ring w hw))
      (T.image (squareMap w hw)) (squareMap w hw d) := by
  let := ambient_tate F
  exact preimage_rational (squareMap w hw) (squareMap_continuous w hw)
    _ _ (fun _ hx ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp hx).map_of_isTateRing
        (squareMap_continuous w hw).continuousAt)) T d

/-- Evaluation before passage to the outer Gauss field. -/
def zeroSection : Ring w hw →+* Base F where
  toFun x := entry 0 x.val
  map_zero' := map_zero _
  map_one' := by
    change entry 0 (1 : ambient F) = 1
    rw [← map_one Disc.C, entry_C, ite_eq_left rfl]
  map_add' _ _ := map_add _ _ _
  map_mul' _ _ := entry_zero_mul _ _

omit [CharP F 2] in
/-- Specialization at πT = 1 on the zero section gives a prime strictly
above the specified support. This works in arbitrary characteristic. -/
theorem prime_above_X :
    ∃ P : Ideal (Ring w hw), P.IsPrime ∧ Ideal.span {discX w hw} < P := by
  have hu : (1 - term (1,1) 1 : Base F) ≠ 0 ∧ ¬ IsUnit (1 - term (1,1) 1 : Base F) := by
    have h : a ≤ ((1 : ℚ) : ℝ) := by simp [a]
    have h' : ((1 : ℚ) : ℝ) ≤ b := by simpa [a] using a_le_b
    simpa using RationalRadius.nonunit 1 (Residue F) h h'
  obtain ⟨M, hM, hle⟩ := (Ideal.span {(1 - term (1,1) 1 : Base F)}).exists_le_maximal
    (mt Ideal.span_singleton_eq_top.mp hu.2)
  let r := zeroSection w hw
  refine ⟨M.comap r, hM.isPrime.comap r, lt_of_le_not_ge ?_ ?_⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    change entry 0 (Disc.X : ambient F) ∈ M
    simp
  · intro h
    have he : r (1 - constant w hw (1,1)) = 1 - term (1,1) 1 := by
      rw [map_sub, map_one]
      change 1 - entry 0 (Disc.C _) = _
      rw [entry_C, ite_eq_left rfl]
    have hm : r (1 - constant w hw (1,1)) ∈ M := by
      rw [he]
      exact hle (Ideal.subset_span (Set.mem_singleton _))
    exact hu.1 (he.symm.trans ((X_dvd_iff w hw _).mp (Ideal.mem_span_singleton.mp (h hm))))

omit [CharP F 2] in
theorem two_le_ringKrullDim : 2 ≤ ringKrullDim (Ring w hw) := by
  obtain ⟨P,hP,hlt⟩ := prime_above_X w hw
  have : (Ideal.span {discX w hw}).IsPrime := by
    rw [← ker_evaluate]
    let : NontriviallyNormedField (Fibre F b) := field irrational_b
    exact RingHom.ker_isPrime _
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [height_X, one_add_one_eq_two] at h
  apply le_trans _ P.height_le_ringKrullDim_of_isPrime
  simpa using (WithBot.coe_le_coe.mpr h)

end ScottishThirty.Deformation
end
