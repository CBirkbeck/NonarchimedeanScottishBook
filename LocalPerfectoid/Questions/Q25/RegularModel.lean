module

public import LocalPerfectoid.Questions.Q25.InitialIdeal
public import Mathlib.RingTheory.Regular.RegularSequence

/-! # Integral presentations with regular-sequence reduction

Under this hypothesis, the initial ideal can be computed by reducing
the given list of equations. The proof minimizes a single coefficient
modulo the earlier equations at each step.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber
open scoped NormedField Valued

variable {K I : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype I]

local notation "T" => Disc.Tate I K
local notation "T°" => powerBoundedSubring T
local notation "P" => MvPolynomial I 𝓀[K]
local notation "ρ" => Disc.red (I := I) (K := K)

def leading (J : Ideal (Disc.Tate I K)) : Ideal P :=
  Ideal.map ρ (J.comap T°.subtype)

omit [CompleteSpace K] [Fintype I] in
theorem leading_eq {A : Type} [CommRing A] [Algebra K A] (q : T →ₐ[K] A) :
    initialIdeal q = leading (RingHom.ker q.toRingHom) := rfl

omit [CompleteSpace K] [Fintype I] in
theorem leading_quotient (J : Ideal T) :
    initialIdeal (Ideal.Quotient.mkₐ K J) = leading J := by
  rw [leading_eq]
  change leading (RingHom.ker (Ideal.Quotient.mk J)) = _
  rw [Ideal.mk_ker]

omit [CompleteSpace K] [Fintype I] in
theorem leading_mem (J : Ideal T) (x : T°) (hx : (x : T) ∈ J) : ρ x ∈ leading J :=
  Ideal.mem_map_of_mem ρ (Ideal.mem_comap.mpr hx)

theorem leading_step (J : Ideal T) (f : T°)
    (h : ∀ y : P, ρ f * y ∈ leading J → y ∈ leading J) :
    leading (J ⊔ Ideal.span {(f : T)}) = leading J ⊔ Ideal.span {ρ f} := by
  refine le_antisymm ?_ (sup_le (Ideal.map_mono (Ideal.comap_mono le_sup_left))
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (leading_mem _ f (le_sup_right (a := J) (Ideal.mem_span_singleton.mpr dvd_rfl)))))
  intro e he
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective ρ Disc.red_surj).mp he
  obtain ⟨u, hu, v, hv, hx⟩ := Submodule.mem_sup.mp
    (show (x : T) ∈ J ⊔ Ideal.span {(f : T)} from hx)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
  let q := Ideal.Quotient.mkₐ K J
  obtain ⟨y, c, hy, hc, hmin⟩ := minimal_lift q (Ideal.Quotient.mkₐ_surjective K J) (q b)
  have hu' : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  have he : q (x : T) = q (f : T) * q y := by
    rw [← hx, map_add, hu', zero_add, map_mul, hy]
  have hn : ‖y‖ ≤ 1 := by
    by_contra! hn
    have hc' : 1 < ‖c‖ := hn.trans_eq hc.symm
    have hc0 := norm_pos_iff.mp (zero_lt_one.trans hc')
    have hcy : ‖c⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, ← hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
    let z : T° := ⟨c⁻¹ • y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hcy)⟩
    have hz : q (z : T) = c⁻¹ • q b := (map_smul q c⁻¹ y).trans (congrArg _ hy)
    have hx' : ‖(x : T)‖ ≤ 1 := by
      exact Subring.mem_unitClosedBall.mp
        (TauCeti.MvPowerSeries.powerBoundedSubring_eq_unitClosedBall.le x.property)
    have hmem : ρ f * ρ z ∈ leading J := by
      rw [← map_mul, ← leading_quotient, mem_initialIdeal]
      refine ⟨c⁻¹ • (x : T), ?_, ?_⟩
      · rw [norm_smul, norm_inv]
        exact (mul_le_of_le_one_right (by positivity) hx').trans_lt (inv_lt_one_of_one_lt₀ hc')
      · change q _ = q ((f : T) * (z : T))
        rw [map_smul, he, map_mul, hz, hy, mul_smul_comm]
    have hz' := h (ρ z) hmem
    rw [← leading_quotient, mem_initialIdeal] at hz'
    obtain ⟨a, ha, ha'⟩ := hz'
    change q a = q (z : T) at ha'
    have hle := hmin (c • a) (by rw [map_smul, ha', hz, smul_inv_smul₀ hc0])
    rw [norm_smul, ← hc] at hle
    exact (mul_lt_of_lt_one_right (zero_lt_one.trans hc') ha).not_ge hle
  let t : T° := ⟨y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hn)⟩
  have hx' : ((x - f * t : T°) : T) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q ((x : T) - (f : T) * y) = 0
    rw [map_sub, map_mul, he, sub_self]
  refine Submodule.mem_sup.mpr ⟨_, leading_mem J _ hx', _,
    Ideal.mem_span_singleton.mpr (dvd_mul_right (ρ f) (ρ t)), ?_⟩
  rw [map_sub, map_mul, sub_add_cancel]

open RingTheory.Sequence

theorem regular_cancel {R : Type} [CommRing R] {J : Ideal R} {f : R}
    (h : IsSMulRegular (R ⧸ (J • (⊤ : Submodule R R))) f) (y : R) (hy : f * y ∈ J) :
    y ∈ J := by
  have e : (J • (⊤ : Submodule R R)) = J := Ideal.mul_top J
  rw [e] at h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h
  change f • (Ideal.Quotient.mk J y) = f • (0 : R ⧸ J)
  rw [smul_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr hy : Ideal.Quotient.mk J (f * y) = 0)

/-- Reducing a regular sequence computes the whole initial ideal. -/
theorem leading_of_regular (fs : List T°)
    (h : IsWeaklyRegular P (fs.map ρ)) :
    leading (Ideal.ofList (fs.map T°.subtype)) = Ideal.ofList (fs.map ρ) := by
  induction fs using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, Ideal.ofList_nil]
    rw [leading, Ideal.comap_bot_of_injective _ (powerBoundedSubring _).subtype_injective,
      Ideal.map_bot]
  | append_singleton fs f ih =>
    rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff] at h
    simp only [List.map_append, List.map_singleton, Ideal.ofList_append, Ideal.ofList_singleton,
      Subring.coe_subtype]
    have he := ih h.1
    simp only [Subring.coe_subtype] at he
    rw [leading_step, he]
    rw [he]
    exact regular_cancel h.2

section Application

open TauCeti.Perfectoid TensorProduct

variable {R : Type} [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [CompleteSpace R]
    [Nontrivial R] (hR : IsAffinoidAlgebra K R) (f : R →ₐ[K] R) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

include hf in
/-- A bounded criterion using just the equations of the presentation
and ordinary polynomial algebra over the residue field. -/
theorem regular_test (q : T →ₐ[K] R) (hq : Surjective q)
    (fs : List T°) (he : RingHom.ker q.toRingHom = Ideal.ofList (fs.map T°.subtype))
    (hs : IsWeaklyRegular P (fs.map ρ)) (hr : (Ideal.ofList (fs.map ρ)).IsRadical) :
    AffinoidLimit f.toRingHom p ↔ Condition hR f p := by
  have h : (initialIdeal q).IsRadical := by rw [leading_eq, he, leading_of_regular fs hs]; exact hr
  apply affinoid_iff hR f p hf q
  intro x
  obtain ⟨y, hy, hxy⟩ := distinguished hR q hq h x
    (hR.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp x.property))
  refine ⟨⟨y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hy)⟩, Subtype.ext ?_⟩
  rw [AlgHom.coe_powerBoundedMap]
  exact hxy

variable (n : ℕ) {L : Type} [NontriviallyNormedField L] [NormedAlgebra K L]
    [FiniteDimensional K L]

include hf in
/-- The same explicit hypothesis suffices after arbitrary finite
extension of scalars on the reduced image of an iterate. -/
theorem regular_test_extension :
    letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
    ∀ (q : ↥(Disc.Tate I L) →ₐ[L] L ⊗[K] Q f n), Surjective q →
      ∀ fs : List ↥(powerBoundedSubring (Disc.Tate I L)),
      RingHom.ker q.toRingHom = Ideal.ofList (fs.map Subtype.val) →
      IsWeaklyRegular (MvPolynomial I 𝓀[L]) (fs.map Disc.red) →
      (Ideal.ofList (fs.map Disc.red)).IsRadical →
      (AffinoidLimit f.toRingHom p ↔ Condition hR f p) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  intro q hq fs he hs hr
  apply radical_test hR f hf p n q hq
  have lead := leading_of_regular fs hs
  simp only [Subring.coe_subtype] at lead
  rw [leading_eq, he, lead]
  exact hr

end Application
end ScottishTwentyFive.Eventual
end
