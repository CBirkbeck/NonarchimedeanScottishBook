module
public import LocalPerfectoid.Questions.Q20.ContentApprox
public import LocalPerfectoid.Questions.Q20.ContentDetect

/-! # Scalar functionals preserve principal radicals over an integral perfectoid base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    (p : ℕ) [hp : Fact p.Prime] [IsIntegralPerfectoid p S] (hs : SwanSeminormal T)

include p hs in
/-- No finiteness or flatness is needed for principal radical descent. -/
theorem full : Full S T := by
  intro q hq l d hd v hv
  by_cases hpq : (p : S) ∈ q
  · exact vertical hs q hpq l d hd v hv
  obtain ⟨b, hb⟩ := hv
  let n := b + 1
  have hn : 0 < n := Nat.succ_pos _
  have h : algebraMap S T d ∣ v ^ n :=
    (Ideal.mem_span_singleton.mp hb).trans (pow_dvd_pow v (Nat.le_succ _))
  obtain ⟨D⟩ := data_of_integral p S
  let s := 2 * n
  have he : s ≤ p ^ s := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero s hp.out.ne_zero)
  have hle : 2 * n ≤ r + 1 := he.trans_eq hr
  have hh := close_power (p := p) (coefficient_approx hs hn h l D hle s hr)
  have hq' := hq.mem_of_pow_mem _ (hq.mem_of_pow_mem _ (q.mem_of_dvd hh hd))
  exact hq.mem_of_pow_mem _ ((hq.mem_or_mem hq').resolve_left hpq)

include p hs in
/-- Every finite projective Swan algebra over an integral perfectoid
base is étale, also in the presence of p-torsion. -/
theorem swan_etale [Module.Finite S T] [Module.Projective S T] : Algebra.Etale S T :=
  etale_projective p (full p hs)

end ScottishTwenty.Content
end
