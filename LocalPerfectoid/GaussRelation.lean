module

public import TauCeti.RingTheory.Huber.Pair
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Clearing a single rational relation with integral coefficients

If an integral polynomial vanishes at `f / g` in the algebraic localisation
and either `f` or `g` is a unit of the ambient ring, multiplication by
either one makes the polynomial an integral multiple of `g X - f`.
The proof works with zero divisors and does not use any spectral theory.
-/

public section
namespace LocalPerfectoid.ScottishBook

open TauCeti.Huber Polynomial

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

private theorem linear_dvd_of_eval₂_eq_zero (f g : A) [IsLocalization.Away g S]
    (hu : IsUnit f ∨ IsUnit g) (x : S) (hx : algebraMap A S g * x = algebraMap A S f)
    (e : A[X]) (hz : e.eval₂ (algebraMap A S) x = 0) : C g * X - C f ∣ e := by
  let I : Ideal A[X] := Ideal.span {C g * X - C f}
  let q := Ideal.Quotient.mk I
  let c := q.comp C
  have heq : c g * q X = c f := by
    apply sub_eq_zero.mp
    change q (C g) * q X - q (C f) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hg : IsUnit (c g) := by
    rcases hu with h|h
    · apply isUnit_of_mul_isUnit_left (y := q X)
      rw [heq]
      exact h.map c
    exact h.map c
  let u : S →+* A[X] ⧸ I := IsLocalization.Away.lift g hg
  have hc (a : A) : u (algebraMap A S a) = c a :=
    IsLocalization.Away.lift_eq g hg a
  have hx' : u x = q X := by
    apply hg.mul_left_cancel
    rw [heq, ← hc, ← map_mul, hx, hc]
  have h : u.comp (eval₂RingHom (algebraMap A S) x) = q := by
    apply Polynomial.ringHom_ext
    · intro a
      change u (eval₂ (algebraMap A S) x (C a)) = c a
      rw [eval₂_C, hc]
    · change u (eval₂ (algebraMap A S) x X) = q X
      rw [eval₂_X, hx']
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem (I := I) |>.mp
  change q e = 0
  rw [← h]
  change u (e.eval₂ (algebraMap A S) x) = 0
  rw [hz, map_zero]

/-- The coefficient estimate for a linear polynomial over an integrally
closed subring. The key is that the span of 1 and the coefficients of
`g b` is closed under multiplication, by a recurrence in the first index. -/
theorem linear_gauss_coeff (R : Subring A) [IsIntegrallyClosedIn R A]
    (f g : A) (b : A[X])
    (h : ∀ n, ((C g * X - C f) * b).coeff n ∈ R) (n : ℕ) :
    f * b.coeff n ∈ R ∧ g * b.coeff n ∈ R := by
  let x : ℕ → A := fun i ↦ g * b.coeff i
  have h₀ : f * b.coeff 0 ∈ R := by
    simpa only [sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      mul_zero, zero_sub, neg_neg] using R.neg_mem (h 0)
  have hs (i : ℕ) : x i - f * b.coeff (i + 1) ∈ R := by
    simpa only [x, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul] using h (i + 1)
  let t : Set A := insert 1 (Set.range x)
  have ht : t.Finite := by
    apply Set.Finite.insert
    refine (((Set.finite_Iic b.natDegree).image x).insert 0).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ b.natDegree
    · exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (by
        simp [x, coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]))
  let M := Submodule.span R t
  have h1 : (1 : A) ∈ M := Submodule.subset_span (Set.mem_insert ..)
  have hx (i : ℕ) : x i ∈ M := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have scale {a z : A} (ha : a ∈ R) (hz : z ∈ M) : a * z ∈ M :=
    M.smul_mem (⟨a,ha⟩ : R) hz
  have hmul (i j : ℕ) : x i * x j ∈ M := by
    induction i generalizing j with
    | zero =>
      have he : x 0 * x j = (x j - f * b.coeff (j+1)) * x 0 + (f * b.coeff 0) * x (j+1) := by
        dsimp [x]
        ring
      rw [he]
      exact M.add_mem (scale (hs _) (hx _)) (scale h₀ (hx _))
    | succ i ih =>
      have he : x (i+1) * x j = (x j - f * b.coeff (j+1)) * x (i+1)
          + (x i * x (j+1) - (x i - f * b.coeff (i+1)) * x (j+1)) := by
        dsimp [x]
        ring
      rw [he]
      exact M.add_mem (scale (hs _) (hx _)) (M.sub_mem (ih _) (scale (hs _) (hx _)))
  have hM : M * M ≤ M := by
    dsimp [M]
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, c, hc, rfl⟩
    change a * c ∈ M
    rcases Set.mem_insert_iff.mp ha with rfl|⟨i,rfl⟩
    · rw [one_mul]
      exact Submodule.subset_span hc
    rcases Set.mem_insert_iff.mp hc with rfl|⟨j,rfl⟩
    · rw [mul_one]
      exact hx _
    exact hmul i j
  let D := M.toSubalgebra h1 (fun _ _ ha hc ↦ hM (Submodule.mul_mem_mul ha hc))
  have hg (i : ℕ) : x i ∈ R := by
    have hi := IsIntegral.of_mem_of_fg D (Submodule.fg_span ht) (x i) (hx i)
    obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
    exact ha ▸ a.property
  refine ⟨?_, hg n⟩
  cases n with
  | zero => exact h₀
  | succ n => simpa using R.sub_mem (hg n) (hs n)

variable [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

theorem gaussRelation (f g : A) [IsLocalization.Away g S]
    (hu : IsUnit f ∨ IsUnit g) (x : S) (hx : algebraMap A S g * x = algebraMap A S f)
    (e : Polynomial A) (he : ∀ n, e.coeff n ∈ powerBoundedSubring A)
    (hz : e.eval₂ (algebraMap A S) x = 0) (μ : A) (hμ : μ = f ∨ μ = g) :
    ∃ b : Polynomial A, (∀ n, b.coeff n ∈ powerBoundedSubring A) ∧
      C μ * e = (C g * X - C f) * b := by
  obtain ⟨b,rfl⟩ := linear_dvd_of_eval₂_eq_zero f g hu x hx e hz
  refine ⟨C μ * b,fun n ↦ ?_,mul_left_comm _ _ _⟩
  have := (isRingOfIntegralElements_powerBoundedSubring A).isIntegrallyClosedIn
  have hb := linear_gauss_coeff (powerBoundedSubring A) f g b he n
  rw [coeff_C_mul]
  rcases hμ with rfl|rfl
  · exact hb.1
  exact hb.2

/-- Every relation over the power-bounded subring of a Huber ring is
divisible by the defining linear relation after multiplication by either
the numerator or the denominator, if one is a unit in the ambient ring. -/
theorem gaussRelationPB (f g : powerBoundedSubring A) [IsLocalization.Away (g:A) S]
    (hu : IsUnit (f:A) ∨ IsUnit (g:A)) (x : S)
    (hx : algebraMap A S (g:A) * x = algebraMap A S (f:A))
    (e : Polynomial (powerBoundedSubring A))
    (hz : e.eval₂ ((algebraMap A S).comp (powerBoundedSubring A).subtype) x = 0)
    (μ : powerBoundedSubring A) (hμ : μ = f ∨ μ = g) :
    ∃ b : Polynomial (powerBoundedSubring A), C μ * e = (C g * X - C f) * b := by
  let ι := (powerBoundedSubring A).subtype
  have he (n : ℕ) : (e.map ι).coeff n ∈ powerBoundedSubring A := by
    rw [coeff_map]
    exact (e.coeff n).property
  obtain ⟨c,hc,h⟩ := gaussRelation (f:A) (g:A) hu x hx (e.map ι) he
    (by rw [eval₂_map]; exact hz) μ (hμ.imp (congrArg ι) (congrArg ι))
  have hl : c ∈ Polynomial.lifts ι := by
    exact (lifts_iff_coeff_lifts c).mpr (fun n ↦ ⟨⟨c.coeff n,hc n⟩,rfl⟩)
  obtain ⟨b,hb⟩ := (Polynomial.mem_lifts c).mp hl
  refine ⟨b,Polynomial.map_injective ι (powerBoundedSubring A).subtype_injective ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul,
    map_X, map_C, map_C, map_C, hb]
  exact h

end LocalPerfectoid.ScottishBook
