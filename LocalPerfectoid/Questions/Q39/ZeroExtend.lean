module

public import LocalPerfectoid.Questions.Q39.DegreeZero

/-! # Global sections above a prescribed stage

A section represented on a list h has a representative on f h via the
second projection. This preserves the exponent even when the denominators
are zero divisors. In particular the prescribed first factor f costs no
increase in the exponent in degree zero.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization

variable {R α β : Type*} [CommRing R] {k m : ℕ} (f : α → R) (h : β → R)

def projectSecond (t : Fin k → α × β) :
    Loc h (Prod.snd ∘ t) →+* Loc (combine f h) t :=
  Away.lift _ (Away.isUnit_of_dvd (den (combine f h) t) (S := Loc (combine f h) t)
    (dvd_of_mul_left_eq _ (den_product f h t).symm))

theorem projectSecond_map (t : Fin k → α × β) (a : R) :
    projectSecond f h t (algebraMap R _ a) = algebraMap R _ a :=
  Away.lift_eq _ _ _

def secondPull (m k : ℕ) : Cochains R β k →ₗ[R] Cochains R (α × β) k :=
  pull Prod.snd (fun p ↦ f p.1 ^ m) k

theorem secondPull_apply (m : ℕ) (x : Cochains R β k) (t : Fin k → α × β) :
    secondPull f (β := β) m k x t = den f (Prod.fst ∘ t) ^ m * x (Prod.snd ∘ t) := by
  simp only [secondPull, pull_apply, Finset.prod_pow, den, Function.comp_apply]

theorem secondPull_fraction (m : ℕ) (x : Cochains R β k) (t : Fin k → α × β) :
    fraction (combine f h) m (secondPull f m k x) t =
      projectSecond f h t (fraction h m x (Prod.snd ∘ t)) := by
  apply (Away.algebraMap_pow_isUnit (S := Loc (combine f h) t)
    (den (combine f h) t) m).mul_left_cancel
  have he := congrArg (projectSecond f h t) (spec h m x (Prod.snd ∘ t))
  rw [map_mul, map_pow, projectSecond_map, projectSecond_map] at he
  rw [spec, secondPull_apply, map_mul, map_pow,
    congrArg (algebraMap R (Loc (combine f h) t)) (den_product f h t),
    map_mul, mul_pow, mul_assoc, he]

theorem secondPull_cycle {x : Cochains R β k} (hx : x ∈ cycles h m k) :
    secondPull f m k x ∈ cycles (combine f h) m k := by
  refine ⟨⟨hx.1.1.pullback _ _, ?_⟩, ?_⟩
  · intro t
    rw [secondPull_apply, span_combine, mul_pow]
    refine Ideal.mul_mem_mul ?_ (hx.1.2 _)
    rw [pow_mul]
    exact Ideal.pow_mem_pow (den_mem f _) m
  · apply LinearMap.mem_ker.mpr
    unfold secondPull
    rw [differential_pull _ _ (fun j ↦ h j ^ m) _ (fun j ↦ by
      rw [combine, mul_pow, mul_comm]), LinearMap.mem_ker.mp hx.2, map_zero]

def secondCycle (m k : ℕ) : cycles h m k →ₗ[R] cycles (combine f h) m k :=
  ((secondPull f m k).comp (cycles h m k).subtype).codRestrict _
    (fun x ↦ secondPull_cycle f h x.property)

namespace Global
variable {B : Type*} [CommRing B] {A : Subring B} {ι κ : Type}
  [Finite ι] [Finite κ] (g : ι → A) (u : κ → A)

theorem represents_second {b : B} (x : cycles u m 1)
    (hx : Represents u (realize u 1 m x) b) :
    Represents (combine g u) (realize (combine g u) 1 m (secondCycle g u m 1 x)) b := by
  obtain ⟨l, y, hy, he⟩ := hx
  refine ⟨l, secondPull g l 1 y, ?_, fun t ↦ ?_⟩
  · funext t
    change _ = fraction (combine g u) m (secondPull g m 1 x.val) t
    rw [secondPull_fraction, secondPull_fraction]
    exact congrArg (projectSecond g u t) (congrFun hy (Prod.snd ∘ t))
  rw [secondPull_apply, Subring.coe_mul, Subring.coe_pow, he, den_product, Subring.coe_mul,
    mul_pow, mul_assoc]

end Global

namespace Integral
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Global

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {A : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ A → IsPowerBounded a) (hP : P.ringOfDefinition ≤ A)
  (hs : (sections P A).IsSheaf) {π : A} (hπ : IsPseudoUniformizer (π : B))
  {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
  (g : ι → A) (hg : Admissible g π)

theorem toZero_second (u : κ → A) (hu : Admissible u π) (x : cycles u m 1) :
    toZero hR hP hs hπ (combine g u) (admissible_product g u hg hu)
      (realize (combine g u) 1 m (secondCycle g u m 1 x)) =
    toZero hR hP hs hπ u hu (realize u 1 m x) := by
  apply congrArg (zeroEquiv hR hP hs).symm
  apply Subtype.ext
  exact congrArg (fun b : B ↦ globalMap P A b)
    (scalar_unique (combine g u) hπ.isUnit (admissible_product g u hg hu)
      (represents_value ..) (represents_second g u x (represents_value ..)))

theorem toZero_extend_one (s : H hR hP hs 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (u : κ → A) (hu : Admissible u π)
      (x : cycles (combine g u) 1 1), toZero hR hP hs hπ (combine g u)
        (admissible_product g u hg hu) (realize (combine g u) 1 1 x) = s := by
  obtain ⟨κ, hκ, hne, u, hu, x, hx⟩ := toZero_surjective hR hP hs hπ s
  exact ⟨κ, hκ, hne, u, hu, _, (toZero_second hR hP hs hπ g hg u hu x).trans hx⟩

theorem toZero_extend (s : H hR hP hs 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (u : κ → A) (hu : Admissible u π)
      (z : closed (combine g u) 1), toZero hR hP hs hπ (combine g u)
        (admissible_product g u hg hu) z = s := by
  obtain ⟨κ, hκ, hne, u, hu, x, hx⟩ := toZero_extend_one hR hP hs hπ g hg s
  exact ⟨κ, hκ, hne, u, hu, _, hx⟩

end Integral
end ScottishThirtyNine.Charts
end
