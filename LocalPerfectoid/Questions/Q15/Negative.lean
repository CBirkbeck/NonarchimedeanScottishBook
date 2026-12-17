module
public import LocalPerfectoid.Questions.Q15.Colon
public import LocalPerfectoid.Questions.Q15.Impossible
public import LocalPerfectoid.Questions.Q15.Residue
public import LocalPerfectoid.Questions.Q15.Series

/-! # Noncoherence from an algebraic empty-chain obstruction

This refines the argument of Wang, *Spherical Completeness, Coherence,
and GCD Properties of Formal Power Series and Witt Vector Rings*, §6.
The second witness is an additive series. Uniform divisibility in the
linear-factor quotients suffices, so the construction stays in W(V).
-/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Obstruction

open WittVector Finset
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] [ValuationRing V] (D : Obstruction p V)
local notation "R" => WittVector p V

theorem complementary {f : R} (hf : ∀ n, (p : R) ^ n ∣ f - D.partialProduct n)
    (i : ℕ) {x : R} (hx : f = D.factor i ^ (p ^ (i + 1)) * x) :
    Regular (D.factor i) x := by
  obtain ⟨k, hk⟩ := D.high i
  let n := i + k + 1
  obtain ⟨y, hy, hd⟩ := D.prefix_div i n (by unfold n; omega)
  have hne : constantCoeff (D.factor i) ≠ 0 := by rw [D.factor_reduce]; exact D.a_ne _
  apply detect (p : R) (p_regular hne) k (y := y)
  · let q := Ideal.Quotient.mk (Ideal.span {D.factor i})
    have he : q (teichmuller p (D.a i)) = q (p : R) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
    have h' := map_dvd q (map_dvd (teichmuller p) hk)
    rw [map_pow, map_pow, he, ← map_pow] at h'
    exact hd.trans h'
  have hd' := (pow_dvd_pow (p : R) (show k + 1 ≤ n by unfold n; omega)).trans (hf n)
  rw [hx, hy, ← mul_sub] at hd'
  exact ((regular_p hne).pow_left witt_p_ne (k + 1)).pow_right (p ^ (i + 1)) _ hd'

include D in
/-- A bounded chain with summably small decrements and empty intersection
in the valuation domain obstructs coherence of its full Witt ring. -/
theorem not_coherent : ¬TauCeti.IsCoherentRing R := by
  intro h
  obtain ⟨f, hf, ht, hd⟩ := D.first
  have hv (i : ℕ) : D.factor i ^ (p ^ (i + 1)) ∣ f :=
    (dvd_prod_of_mem (fun j ↦ D.factor j ^ (p ^ (j + 1)))
      (mem_range.mpr (Nat.lt_succ_self i))).trans (hd (i + 1))
  choose F hF using hv
  obtain ⟨g, hg, hreg⟩ := D.second f hd F hF (fun i ↦ D.complementary ht i (hF i))
  obtain ⟨Q, hQ⟩ := principal_colon (f := f) (hf ▸ D.b_ne) g
  exact D.impossible f g Q hf hQ hd hg hreg

end ScottishFifteen.Obstruction
end
