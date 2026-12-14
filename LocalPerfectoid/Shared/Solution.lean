module

public import LocalPerfectoid.Shared.Problem
public import LocalPerfectoid.Shared.Theorem

/-! # The uniform counterexample in every prime characteristic -/

@[expose] public section

namespace LocalPerfectoid

/-- The only hypothesis is the primality of the chosen characteristic. -/
theorem solution (p : ℕ) (hp : p.Prime) : Statement p := by
  obtain ⟨A, hr, hd, hch, hus, ha, hi, ht, hc, hs, hu, hz, hn, hne, ι, fin, c,
    hcard, hperf, hcover⟩ := exists_uniform_locally_perfectoid_not_perfectoid p hp
  let e : Fin 8 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨A, hr, hd, hch, hus, ha, hi, ht, hc, hs, hu, hz, hn, hne,
    fun i => (c (e i)).nums, fun i => (c (e i)).den, fun i => (c (e i)).span,
    fun P i => ⟨(c (e i)).hden P, hperf P (e i)⟩, ?_⟩
  rw [hcover]
  ext v
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨e j,hj⟩

/-- A parameter-free example at the prime 2. -/
theorem solution_two : Statement 2 := solution 2 Nat.prime_two

end LocalPerfectoid
