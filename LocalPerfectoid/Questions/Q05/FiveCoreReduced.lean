module
public import LocalPerfectoid.Questions.Q05.FiveNegativeConstants

public section
namespace ScottishFive
open Polynomial


/-- A prime of the base remains radical in the branch ring if it divides
none of the gluing polynomials. -/
theorem branches_prime_dvd {B : Type*} [CommRing B] [IsDomain B]
    (g : ℕ → B) (p : ℕ) (hp : Prime (p : B)) (hg : ∀ i, ¬ (p : B) ∣ g i)
    (x : branches (RingHom.id B) g) (n : ℕ) (hx : (p : branches (RingHom.id B) g) ∣ x ^ n) :
    (p : branches (RingHom.id B) g) ∣ x := by
  have hdiv (f : branches (RingHom.id B) g →+* B) : (p : B) ∣ f x := by
    apply hp.dvd_of_dvd_pow (n := n)
    simpa only [map_pow, map_natCast] using map_dvd f hx
  obtain ⟨a, ha⟩ := hdiv (head (RingHom.id B) g)
  choose b hb using fun i ↦ hdiv (branch (RingHom.id B) g i)
  change x.val.1 = (p : B) * a at ha
  change ∀ i, x.val.2 i = (p : B) * b i at hb
  have hm : (a, b) ∈ branches (RingHom.id B) g := by
    constructor
    · intro i
      change g i ∣ b i - a
      have hcongr : g i ∣ x.val.2 i - x.val.1 := x.property.1 i
      obtain ⟨z, hz⟩ := hcongr
      rw [hb, ha, ← mul_sub] at hz
      obtain ⟨w, hw⟩ := (hp.dvd_or_dvd (a := g i) (b := z) ⟨b i - a, hz.symm⟩).resolve_left (hg i)
      refine ⟨w, mul_left_cancel₀ hp.ne_zero ?_⟩
      rw [hz, hw, mul_left_comm]
    · refine x.property.2.subset ?_
      intro i hi
      change x.val.2 i ≠ x.val.1
      rw [hb, ha]
      exact fun h => hi (mul_left_cancel₀ hp.ne_zero h)
  refine ⟨⟨(a,b), hm⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext ha (funext hb)

/-- The special fibre of the polynomial branch base is reduced. -/
theorem branch_p_saturated (p : ℕ) [Fact p.Prime] :
    ∀ x : BranchBase iterPoly, ∀ n : ℕ, 0 < n →
      (p : BranchBase iterPoly) ∣ x ^ n → (p : BranchBase iterPoly) ∣ x := by
  intro x n _ hx
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hpp : Prime (p : ℤ[X]) := by simpa using prime_C_iff.mpr hp
  refine branches_prime_dvd (fun i => iterPoly i ^ (i+1)) p hpp ?_ x n hx
  intro i hi
  have he : eval (1 : ℤ) (iterPoly i) = 1 := by
    clear hi
    induction i with
    | zero => simp [iterPoly]
    | succ i ih => simp [iterPoly, ih]
  apply hp.not_dvd_one
  simpa [he] using map_dvd (evalRingHom (1 : ℤ)) hi

end ScottishFive
