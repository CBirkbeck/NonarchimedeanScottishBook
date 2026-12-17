module

public import LocalPerfectoid.Questions.Q25.TwentyFiveComponents
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # A uniform bound on the original tower with permuted components

There is no need to take a common return time. For c components of
p-rank at most d the test on their product uses at most c*d iterations.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Components
open Function Module TauCeti.Huber TauCeti.Perfectoid

variable {D C : Type*} [CommRing D] [Fintype C]
  (L : C → Type*) [∀ i, Field (L i)] (ρ : (∀ i, L i) →+* (∀ i, L i))

/-- A unital injective endomorphism of the product induces a permutation.
No choice of the permutation is needed in the main criterion. -/
theorem permutes (hi : Injective ρ) :
    ∃ τ : C → C, Injective τ ∧ ∀ i x y, x (τ i) = y (τ i) → ρ x i = ρ y i := by
  classical
  let e (i : C) := Pi.single i (1 : L i)
  have hsum : ∑ i, e i = 1 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [e]
    · intro i _ h
      simp [e, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  have hex (i : C) : ∃ j, ρ (e j) i ≠ 0 := by
    by_contra! h
    have hs := congrArg (fun x : ∀ i, L i ↦ x i) (congrArg ρ hsum)
    simp [map_sum, Finset.sum_apply, h] at hs
  choose τ hτ using hex
  have dep (i : C) (x y : ∀ i, L i) (he : x (τ i) = y (τ i)) : ρ x i = ρ y i := by
    have h : e (τ i) * x = e (τ i) * y := by
      funext j
      by_cases hj : j = τ i
      · subst j; simp [he]
      · simp [e, Pi.single_eq_of_ne hj]
    apply mul_left_cancel₀ (hτ i)
    exact congrArg (fun z : ∀ i, L i ↦ z i) (by rw [← map_mul, ← map_mul, h] :
      ρ (e (τ i)) * ρ x = ρ (e (τ i)) * ρ y)
  refine ⟨τ, Finite.injective_iff_surjective.mpr ?_, dep⟩
  intro j
  by_contra! hj
  have h : e j = 0 := hi (funext fun i ↦ dep i _ _ (by simp [e, Pi.single_eq_of_ne (hj i)]))
  have := congrFun h j
  simp [e] at this

/-- The shortest positive return gives an endomorphism of a single factor. -/
theorem return_map (hi : Injective ρ) (i : C) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card C ∧ ∃ f : L i →+* L i,
      ∀ k x, (ρ ^ (n * k)) x i = (f ^ k) (x i) := by
  classical
  obtain ⟨τ, hinj, dep⟩ := permutes L ρ hi
  have dep' (m : ℕ) (j : C) (x y : ∀ i, L i) (h : x (τ^[m] j) = y (τ^[m] j)) :
      (ρ ^ m) x j = (ρ ^ m) y j := by
    induction m generalizing j with
    | zero => exact h
    | succ m ih =>
      rw [pow_succ']
      apply dep
      exact ih _ h
  let n := minimalPeriod τ i
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts i)
  have he : τ^[n] i = i := isPeriodicPt_minimalPeriod τ i
  let g (x : L i) := (ρ ^ n) (Pi.single i x) i
  have eq (x : ∀ i, L i) : g (x i) = (ρ ^ n) x i :=
    dep' n i _ _ (by rw [he, Pi.single_eq_same])
  let f : L i →+* L i := {
    toFun := g
    map_zero' := by simpa using eq 0
    map_one' := by simpa using eq 1
    map_add' := fun x y ↦ by simp [g, Pi.single_add]
    map_mul' := fun x y ↦ by
      have h := eq ((Pi.single i x : ∀ i, L i) * Pi.single i y)
      simpa [g] using h }
  refine ⟨n, hn, minimalPeriod_le_card, f, ?_⟩
  intro k x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, pow_add, pow_succ' f]
    exact (eq _).symm.trans (congrArg f ih)

/-- Passing to a positive iterate preserves the existence of eventual roots. -/
theorem iterate_surjective (σ : D →+* D) (p : ℕ) {n : ℕ} (hn : 0 < n) :
    Surjective (fun x : Tower σ ↦ x ^ p) ↔ Surjective (fun x : Tower (σ ^ n) ↦ x ^ p) := by
  rw [surjective_power_iff, surjective_power_iff]
  constructor
  · intro h x
    obtain ⟨m, y, hy⟩ := h x
    have hle : m ≤ n * m := Nat.le_mul_of_pos_left _ hn
    refine ⟨m, (σ ^ (n * m - m)) y, ?_⟩
    rw [← pow_mul, ← map_pow, ← hy]
    change _ = ((σ ^ (n * m - m)) * (σ ^ m)) _
    rw [← pow_add, Nat.sub_add_cancel hle]
  · intro h x
    obtain ⟨m, y, hy⟩ := h x
    exact ⟨n * m, y, by rw [pow_mul]; exact hy⟩

variable [Algebra D (∀ i, L i)] (p : ℕ) [hp : Fact p.Prime]
  [∀ i, CharP (L i) p] [CharP (∀ i, L i) p]
  [IsNoetherian D (integralClosure D (∀ i, L i))]
  (σ : D →+* D) (hi : Injective ρ)
  (hf : Injective (algebraMap D (∀ i, L i)))
  (hfrac : ∀ i (x : L i), ∃ a b,
    (algebraMap D (∀ i, L i)) a i / (algebraMap D (∀ i, L i)) b i = x)
  (hcomp : ∀ a, (algebraMap D (∀ i, L i)) (σ a) = ρ ((algebraMap D (∀ i, L i)) a))
  {d : ℕ} (hd : ∀ i, ∃ e ≤ d, finrank (frobenius (L i) p).fieldRange (L i) = p ^ e)

include hi hf hfrac hcomp hd

/-- A single test on the product of function fields of the reduced special
fibre. The bound is linear in the number of components, including for
permutations with multiple orbits of relatively prime lengths. -/
theorem permutation_criterion :
    Surjective (fun x : Tower σ ↦ x ^ p) ↔
      ∀ z : ∀ i, L i, ∃ y, (ρ ^ (Fintype.card C * d)) z = y ^ p := by
  let j := algebraMap D (∀ i, L i)
  have comm (n : ℕ) (a : D) : j ((σ ^ n) a) = (ρ ^ n) (j a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' ρ]
      exact (hcomp _).trans (congrArg ρ ih)
  let M := Fintype.card C * d
  constructor
  · intro hs z
    suffices ∀ i : C, ∃ y : L i, (ρ ^ M) z i = y ^ p by
      choose y hy using this
      exact ⟨y, funext hy⟩
    intro i
    obtain ⟨n, hn, hn', f, he⟩ := return_map L ρ hi i
    obtain ⟨e, hed, hdeg⟩ := hd i
    have H := (surjective_power_iff (σ ^ n) p).mp
      ((iterate_surjective σ p hn).mp hs)
    have HA (a : D) : ∃ y, (f ^ e) (j a i) = y ^ p := by
      obtain ⟨k, b, hb⟩ := H a
      rw [← pow_mul] at hb
      exact field_bound p f hdeg (j a i) k ⟨j b i, by
        rw [← he, ← comm, hb, map_pow, Pi.pow_apply]⟩
    have HF (a : L i) : ∃ y, (f ^ e) a = y ^ p := by
      obtain ⟨u, v, rfl⟩ := hfrac i a
      obtain ⟨x, hx⟩ := HA u
      obtain ⟨y, hy⟩ := HA v
      exact ⟨x / y, by rw [map_div₀, hx, hy, div_pow]⟩
    have hle : n * e ≤ M := Nat.mul_le_mul hn' hed
    obtain ⟨b, hb⟩ := HF ((ρ ^ (M - n * e)) z i)
    refine ⟨b, ?_⟩
    rw [← hb, ← he]
    change _ = ((ρ ^ (n * e)) * (ρ ^ (M - n * e))) z i
    rw [← pow_add, Nat.add_sub_of_le hle]
  · intro hs
    obtain ⟨e, he⟩ := uniform_height (D := D) (S := ∀ i, L i) p
    apply (surjective_power_iff σ p).mpr
    intro x
    have iter (n : ℕ) : ∃ y, j ((σ ^ (M * n)) x) = y ^ (p ^ n) := by
      induction n with
      | zero => exact ⟨j x, by simp⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨b, hb⟩ := hs y
        refine ⟨b, ?_⟩
        rw [Nat.mul_succ, add_comm, pow_add]
        change j ((σ ^ M) ((σ ^ (M * n)) x)) = _
        rw [comm, hy, map_pow, show (ρ ^ M) y = _ from hb, ← pow_mul, pow_succ']
    obtain ⟨b, hb⟩ := iter (e + 1)
    obtain ⟨a, ha⟩ := he b (e + 1) ⟨_, hb⟩
    exact ⟨M * (e + 1), a, hf (by rw [hb, map_pow, ha, ← pow_mul, pow_succ])⟩

/-- The test is on the original analytic system, with no requirement
that the action on irreducible components be trivial. -/
theorem perfectoid_iff_permuted {A B I : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsTateRing A] [CommRing B] [UniformSpace B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup B] [IsUniform B] [Fintype I]
    {s : powerBoundedSubring A →+* powerBoundedSubring A} {ι : ℕ → A →+* B}
    (P : Presentation s ι) {r : powerBoundedSubring A →+* D} {t : I → powerBoundedSubring A}
    (R : ReductionData p s r σ t) :
    IsPerfectoidTateRing p B ↔
      ∀ z : ∀ i, L i, ∃ y, (ρ ^ (Fintype.card C * d)) z = y ^ p :=
  (P.perfectoid_iff_reduction p R).trans
    (permutation_criterion L ρ p σ hi hf hfrac hcomp hd)

end ScottishTwentyFive.Components
end
