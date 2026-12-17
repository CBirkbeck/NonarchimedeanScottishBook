module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.AdicHom.Basic

/-!
# No tangent vectors to perfectoid Tate rings over valued fields

If the two coordinates of a homomorphism to the dual numbers are continuous,
the infinitesimal coordinate vanishes. The argument works even when p is a
zero divisor. We descend a uniform estimate for D(p^n a) to D(a), without
dividing by p or assuming that the homomorphism is linear over a ground field.
-/

@[expose] public section
namespace ScottishTwentyOne
open Topology Filter Pointwise TauCeti TauCeti.Huber TauCeti.Perfectoid TrivSqZeroExt

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  [IsPerfectoidTateRing p A] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  (f : A →+* TrivSqZeroExt K K)
  (hf : Continuous (fun a ↦ (f a).fst)) (hd : Continuous (fun a ↦ (f a).snd))

include p hf hd in
/-- A continuous homomorphism into the dual numbers kills every tangent direction. -/
theorem derivation_vanishes (a : A) : (f a).snd = 0 := by
  let e := (fstHom K K K).toRingHom.comp f
  have he : Continuous e := hf
  have hb (x : powerBoundedSubring A) : ‖(f x).fst‖ ≤ 1 :=
    isPowerBounded_iff_norm_le_one.mp ((IsAdicHom.of_isTateRing he).isPowerBounded_map
      (mem_powerBoundedSubring.mp x.property))
  let _ := IsPerfectoidTateRing.isUniform p (R := A)
  have small (ε : ℝ) (hε : 0 < ε) : ∀ x : powerBoundedSubring A, ‖(f x).snd‖ < ε := by
    have hU : {x : A | ‖(f x).snd‖ < ε} ∈ 𝓝 0 :=
      (isOpen_lt hd.norm continuous_const).mem_nhds (by simpa using hε)
    obtain ⟨m, hm⟩ := (IsUniform.isBounded_setOf_isPowerBounded (A := A)).exists_pow_mul_subset
      (IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p) hU
    let P (n : ℕ) := ∀ x : powerBoundedSubring A, ‖(p : K) ^ n * (f x).snd‖ < ε
    have hm' : P m := by
      intro x
      have h := hm (Set.mul_mem_mul (Set.mem_singleton ((p : A) ^ m))
        (show (x : A) ∈ {a : A | IsPowerBounded a} from mem_powerBoundedSubring.mp x.property))
      change ‖(f ((p : A) ^ m * x)).snd‖ < ε at h
      simpa only [map_mul, map_pow, map_natCast, snd_mul, fst_pow, fst_natCast, snd_pow,
        snd_natCast, smul_zero, add_zero, smul_eq_mul, mul_zero] using h
    have step (n : ℕ) (hn : P (n + 1)) : P n := by
      intro x
      obtain ⟨b, u, h⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) x
      have h' : (x : A) = (b : A) ^ p + (p : A) * u := by
        have h'' := congrArg (powerBoundedSubring A).subtype (sub_eq_iff_eq_add'.mp h)
        simpa only [map_add, map_pow, map_mul, map_natCast, Subring.subtype_apply] using h''
      have heq : (p : K) ^ n * (f x).snd =
          (f b).fst ^ p.pred * ((p : K) ^ (n + 1) * (f b).snd) + (p : K) ^ (n + 1) * (f u).snd := by
        rw [h', map_add, map_pow, map_mul, map_natCast, snd_add, snd_pow, snd_mul,
          fst_natCast, snd_natCast, smul_zero, add_zero, smul_eq_mul, smul_eq_mul,
          nsmul_eq_mul, mul_add, pow_succ]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [heq]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      refine max_lt ?_ (hn u)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hb b))).trans_lt
        (hn b)
    have down (n : ℕ) : P n → P 0 := by
      induction n with
      | zero => exact id
      | succ n ih => exact fun h ↦ ih (step n h)
    intro x
    simpa only [pow_zero, one_mul] using down m hm' x
  have vanish (x : A) (hx : x ∈ powerBoundedSubring A) : (f x).snd = 0 := by
    by_contra h
    exact (lt_irrefl _) (small _ (norm_pos_iff.mpr h) ⟨x, hx⟩)
  obtain ⟨s, hs⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hs.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _)) a
  have hs' : s ∈ powerBoundedSubring A := mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent hs.isTopologicallyNilpotent)
  have h := vanish _ hn
  rw [map_mul, snd_mul, vanish _ (pow_mem hs' n), smul_zero, zero_add,
    op_smul_eq_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ((hs.isUnit.pow n).map e).ne_zero

end ScottishTwentyOne
