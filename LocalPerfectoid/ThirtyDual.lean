module

public import LocalPerfectoid.ThirtyStalk
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# Evaluation into dual numbers for Problem 30

Power boundedness of a dual number is controlled by its scalar component.
As a result a sequence of continuous derivations at a single valued point
can witness a strictly increasing chain of ideals in its stalk.
-/

@[expose] public section
namespace ScottishThirty

open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology
open TrivSqZeroExt
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
local notation "D" => TrivSqZeroExt K K

local instance naDual : NonarchimedeanRing D :=
  ⟨(inferInstance : NonarchimedeanRing (K × K)).is_nonarchimedean⟩

theorem power_dual (z : D) (hz : ‖z.fst‖ ≤ 1) : IsPowerBounded z := by
  rw [← inl_fst_add_inr_snd_eq z]
  apply IsPowerBounded.add
  · exact (IsPowerBounded.of_norm_le_one hz).map_of_isTateRing
      (f := inlHom K K) TrivSqZeroExt.continuous_inl.continuousAt
  apply IsPowerBounded.of_pow (show 2 ≠ 0 by decide)
  rw [sq, inr_mul_inr]
  exact isPowerBounded_zero

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] {Ap : Subring A} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)

def point (ρ : A →+* K) (hρ : Continuous ρ) : spa Ap :=
  ⟨ValuationSpectrum.comap ρ (normSpaPoint K).val,
    comap_mem_spa hρ (fun _ ha => mem_powerBoundedSubring.mpr
      ((hAp ha).map_of_isTateRing hρ.continuousAt)) (normSpaPoint K).property⟩

theorem point_le (ρ : A →+* K) (hρ : Continuous ρ) (a b : A) :
    (point hAp ρ hρ).val.valuation a ≤ (point hAp ρ hρ).val.valuation b ↔ ‖ρ a‖ ≤ ‖ρ b‖ := by
  rw [valuation_le_iff, point, comap_vle]
  exact vle_iff_norm_le_of_mem_spa (normSpaPoint K).property _ _

theorem point_ne (ρ : A →+* K) (hρ : Continuous ρ) (a : A)
    (ha : (point hAp ρ hρ).val.valuation a ≠ 0) : ρ a ≠ 0 := by
  intro he
  have h := (point_le hAp ρ hρ a 0).mpr (by rw [he, map_zero])
  rw [map_zero] at h
  exact ha (nonpos_iff_eq_zero.mp h)

/-- Any continuous lift of a valued point to dual numbers evaluates
rational germs of the structure presheaf. -/
def dualEval (ρ : A →+* K) (hρ : Continuous ρ)
    (f : A →+* D) (hc : Continuous f) (hf : ∀ a, (f a).fst = ρ a) :
    Evaluator (point hAp ρ hρ) D where
  f := f
  cont := hc
  unit := fun a ha => isUnit_iff_isUnit_fst.mpr
    (isUnit_iff_ne_zero.mpr (by rw [hf]; exact point_ne hAp ρ hρ a ha))
  bounded := by
    intro t s hs h
    apply power_dual
    have hle := (point_le hAp ρ hρ t s).mp h
    rw [fst_mul, norm_mul, hf]
    refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_
    rw [← hf s, ← norm_mul, ← fst_mul]
    simp

/-- A homomorphism and a derivation over it together give a homomorphism
to dual numbers. -/
def dualHom (ρ : A →+* K) (d : A →+ K) (hd : ∀ a b, d (a*b) = ρ a * d b + ρ b * d a) :
    A →+* D where
  toFun a := (ρ a, d a)
  map_zero' := TrivSqZeroExt.ext (map_zero ρ) (map_zero d)
  map_one' := by
    have h := hd 1 1
    simp only [map_one, one_mul] at h
    exact TrivSqZeroExt.ext (map_one ρ)
      (add_left_cancel (a := d 1) (h.symm.trans (add_zero _).symm))
  map_add' a b := TrivSqZeroExt.ext (map_add ρ a b) (map_add d a b)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul ρ a b) ?_
    change d (a*b) = ρ a * d b + d a * ρ b
    rw [hd, mul_comm (d a)]

variable [CompleteSpace K]

/-- Derivation criterion for a nonnoetherian stalk. The sequences have
scalar limit zero. The i-th derivation takes the value one on the
i-th sequence and vanishes on all preceding sequences. The factorization
of the successive differences supplies convergence on rational charts. -/
theorem nonnoetherian_stalk_of_derivations
    (P : PairOfDefinition A) (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    (ρ : A →+* K) (hρ : Continuous ρ)
    (d : ℕ → A →+ K) (hc : ∀ i, Continuous (d i))
    (hd : ∀ i a b, d i (a*b) = ρ a * d i b + ρ b * d i a)
    (u : ℕ → A) (hu : ∀ i, ‖ρ (u i)‖ ≤ 1)
    (z h : ℕ → ℕ → A) (hh : ∀ i, Tendsto (h i) atTop (𝓝 0))
    (hz : ∀ i n, z i (n+1) - z i n = h i n * (u i)^n)
    (hlim : ∀ i, Tendsto (fun n => ρ (z i n)) atTop (𝓝 0))
    (hone : ∀ i n, d i (z i n) = 1)
    (hzero : ∀ i j, i < j → ∀ n, d j (z i n) = 0) :
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp ρ hρ)) := by
  let v (i : ℕ) := dualEval hAp ρ hρ (dualHom ρ (d i) (hd i))
    (hρ.prodMk (hc i)) (fun _ => rfl)
  refine nonnoetherian_stalk P hAp v u ?_ z h hh hz ?_ ?_
  · intro i
    rw [← map_one (point hAp ρ hρ).val.valuation, point_le, map_one, norm_one]
    exact hu i
  · intro i ht
    have hs : Tendsto (fun n => d i (z i n)) atTop (𝓝 0) :=
      TrivSqZeroExt.continuous_snd.continuousAt.tendsto.comp ht
    simp_rw [hone] at hs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs)
  · intro i j hij
    have ht : Tendsto (fun n => d j (z i n)) atTop (𝓝 0) := by
      simp_rw [hzero i j hij]
      exact tendsto_const_nhds
    exact (hlim i).prodMk_nhds ht

end
end ScottishThirty
