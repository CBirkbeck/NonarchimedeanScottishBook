module
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.Normed.Field.Lemmas
public import TauCeti.RingTheory.WittVector.GaussValuation

/-! # Density of the nonzero values in the unit interval for Problem 15 -/

@[expose] public section
namespace ScottishFifteen
open scoped NNReal
open Filter Topology

variable {K O : Type*} [Field K] [CommRing O] [Algebra O K] [IsDomain O]
  {v : Valuation K ℝ≥0} (p : ℕ) [hp : Fact p.Prime] [PerfectRing O p]

omit hp [PerfectRing O p] in
theorem exists_small (hv : v.Integers O) (hf : ¬IsField O) :
    ∃ x : O, 0 < v (algebraMap O K x) ∧ v (algebraMap O K x) < 1 := by
  obtain ⟨I,hI,ht⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hf
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (show (↑(⊥ : Ideal O) : Set O) ⊂ I from hI)
  refine ⟨x,hv.valuation_pos_iff_ne_zero.mpr hx',lt_of_le_of_ne (hv.map_le_one x) ?_⟩
  intro he
  exact ht.ne (I.eq_top_of_isUnit_mem hx (hv.isUnit_iff_valuation_eq_one.mpr he))

omit [IsDomain O] hp in
theorem iterated_root (a : O) (n : ℕ) : ∃ b : O, b ^ (p^n) = a := by
  induction n with
  | zero => exact ⟨a,by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := O) (p := p)).surjective x
    change b ^ p = x at hb
    exact ⟨b, by rw [pow_succ',pow_mul,hb,hx]⟩

include hp in
theorem dense_values (hv : v.Integers O) (hf : ¬IsField O)
    {r s : ℝ≥0} (hrs : r < s) (hs : s ≤ 1) :
    ∃ a : O, r < v (algebraMap O K a) ∧ v (algebraMap O K a) < s := by
  have hs0 := lt_of_le_of_lt zero_le hrs
  obtain ⟨x,hx,hx'⟩ := exists_small hv hf
  have hd : r / s < 1 := (div_lt_one hs0).mpr hrs
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hx hd
  obtain ⟨b,hb⟩ := iterated_root p x n
  let c := v (algebraMap O K b)
  have he : c ^ (p^n) = v (algebraMap O K x) := by
    unfold c
    rw [← map_pow,← map_pow,hb]
  have hlt : r/s < c := by
    by_contra! h
    exact hn.not_ge (he.symm.le.trans ((pow_le_pow_left₀ zero_le h _).trans
      (pow_le_pow_of_le_one zero_le hd.le (Nat.lt_pow_self hp.out.one_lt).le)))
  have hc : c < 1 := by
    by_contra! h
    exact hx'.not_ge ((one_le_pow₀ h).trans he.le)
  obtain ⟨m,hm⟩ := exists_pow_btwn_of_lt_mul ((div_lt_iff₀' hs0).mp hlt) hs0 hs
    (zero_le.trans_lt hlt) hc
  exact ⟨b^m, by rw [map_pow,map_pow]; exact hm⟩

include hp in
theorem sequence_below (hv : v.Integers O) (hf : ¬IsField O)
    {r : ℝ≥0} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ x : ℕ → O, (∀ n, v (algebraMap O K (x n)) < r) ∧
      Tendsto (fun n ↦ v (algebraMap O K (x n))) atTop (𝓝 r) := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictMono_tendsto' hr
  choose x hx using fun n ↦ dense_values p hv hf (hu n).2 hr'
  exact ⟨x,fun n ↦ (hx n).2,tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n ↦ (hx n).1.le) (fun n ↦ (hx n).2.le)⟩

end ScottishFifteen
