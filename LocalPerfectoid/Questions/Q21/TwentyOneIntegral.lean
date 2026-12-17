module

public import LocalPerfectoid.Questions.Q21.TwentyOneCompletion
public import TauCeti.RingTheory.Perfectoid.Field

/-!
# Integral generation and perfectoidness of the unramified base

The completion's unit ball is generated topologically by integral scalars
and the coordinates at all finite stages. We apply the Frobenius criterion
without assuming the characteristic is p.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (c : K)
    [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

local notation "R" => powerBoundedSubring (B p c)

def constant : powerBoundedSubring K →+* R :=
  ((scalar p c).comp (powerBoundedSubring K).subtype).codRestrict _ fun a ↦ by
    rw [integral_iff, RingHom.comp_apply, norm_scalar]
    exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp a.property)

def coord (i : ℕ) : R :=
  ⟨Z p c i, (integral_iff p c _).mpr (norm_Z p c i).le⟩

theorem integral_polynomial (i : ℕ) (g : K[X]) (hg : gauss g ≤ 1) :
    (Completion.coeRingHom (level p c i g) : B p c) ∈
      (Subring.closure (Set.range (constant p c) ∪ Set.range (coord p c))).map
        (powerBoundedSubring (B p c)).subtype := by
  let U := Subring.closure (Set.range (constant p c) ∪ Set.range (coord p c))
  let V := U.map (powerBoundedSubring (B p c)).subtype
  have hz : Z p c i ∈ V := ⟨coord p c i, Subring.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
  have hs (n : ℕ) : scalar p c (g.coeff n) ∈ V := by
    let a : powerBoundedSubring K := ⟨g.coeff n, mem_powerBoundedSubring.mpr
      (IsPowerBounded.of_norm_le_one ((coeff_le_gauss _ _).trans hg))⟩
    exact ⟨constant p c a, Subring.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
  rw [g.as_sum_support_C_mul_X_pow, map_sum, map_sum]
  apply V.sum_mem
  intro n _
  rw [map_mul, map_pow, level_const, map_mul, map_pow]
  exact V.mul_mem (hs n) (V.pow_mem hz n)

/-- Integral polynomials in the finite-stage coordinates are dense in B°. -/
theorem dense_integral :
    Dense (Subring.closure (Set.range (constant p c) ∪ Set.range (coord p c)) : Set R) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨a, ha⟩ := Completion.denseRange_coe.exists_dist_lt (x : B p c)
    (lt_min hε zero_lt_one)
  obtain ⟨i, g, rfl⟩ := repr p c a
  have hle : gauss g ≤ 1 := by
    rw [← norm_level p c i, ← Completion.norm_coe]
    have h1 := (lt_min_iff.mp ha).2.le
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := (integral_iff p c _).mp x.property
    have hh := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    rwa [sub_add_cancel] at hh
  obtain ⟨b, hb, he⟩ := integral_polynomial p c i g hle
  refine ⟨b, hb, ?_⟩
  change dist (x : B p c) ((powerBoundedSubring (B p c)).subtype b) < ε
  rw [he]
  exact (lt_min_iff.mp ha).1

variable [CompleteSpace K]

/-- In either characteristic the Gauss completion is perfectoid if c = s^p
for an integral pseudo-uniformizer s with s^p dividing p. -/
theorem perfectoid_base [IsPerfectoidTateRing p K]
    (s : powerBoundedSubring K) (hs : IsPseudoUniformizer (s : K))
    (he : c = (s : K) ^ p) (hd : s ^ p ∣ (p : powerBoundedSubring K)) :
    IsPerfectoidTateRing p (B p c) := by
  refine base_perfectoid (constant p c) (constant p c s) (hs.map (scalar_continuous p c))
    ?_ (coord p c) ?_ (dense_integral p c)
  · simpa only [map_pow, map_natCast] using map_dvd (constant p c) hd
  · intro i
    refine ⟨-coord p c (i + 1), Subtype.ext ?_⟩
    change Z p c i - Z p c (i + 1) ^ p = scalar p c (s : K) ^ p * -Z p c (i + 1)
    rw [← map_pow, ← he, ← transition_Z p c i]
    ring

theorem perfectoid_base_charP [CharP K p] [PerfectRing K p]
    (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    IsPerfectoidTateRing p (B p c) := by
  have : IsPerfectoidTateRing p K := isPerfectoidTateRing_iff_perfectRing.mpr inferInstance
  let a : powerBoundedSubring K := ⟨s, mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_norm_le_one (isPseudoUniformizer_iff_norm_lt_one.mp hs).2.le)⟩
  refine perfectoid_base p c a hs he ?_
  exact ⟨0, Subtype.ext (by change (p : K) = s ^ p * 0; rw [CharP.cast_eq_zero, mul_zero])⟩

end ScottishTwentyOne.Gauss
