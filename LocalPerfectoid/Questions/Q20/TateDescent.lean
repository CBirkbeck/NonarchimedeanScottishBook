module
public import LocalPerfectoid.Questions.Q20.TateBound
public import LocalPerfectoid.Questions.Q20.TateVertical
public import LocalPerfectoid.Questions.Q20.ContentDetect

/-! # Principal radical descent over a perfectoid Tate base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable (p : ℕ) [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] (hs : SwanSeminormal B)

local notation "O" => powerBoundedSubring A
local notation "j" => algebraMap A B

include p hs in
/-- Every scalar functional preserves principal radicals. The Swan algebra
is purely algebraic, with no topology or finiteness condition. -/
theorem full_tate : Full A B := by
  intro q hq l d hd v hv
  by_cases hpq : (p : A) ∈ q
  · exact vertical_tate hs q hpq l d hd v hv
  have : IsReduced B := reduced_of_swan hs
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    hw.isTopologicallyNilpotent ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _)) d
  let d' : O := ⟨d * w ^ k, hk⟩
  have hd' : d'.val ∈ q := q.mul_mem_right _ hd
  obtain ⟨b, hb⟩ := hv
  let n := b + 1
  have hn : 0 < n := Nat.succ_pos _
  have h : j d'.val ∣ v ^ n := by
    apply dvd_trans _ ((Ideal.mem_span_singleton.mp hb).trans (pow_dvd_pow _ (Nat.le_succ _)))
    change j (d * w ^ k) ∣ j d
    rw [map_mul]
    simpa only [mul_one] using mul_dvd_mul (dvd_refl (j d)) (((hw.isUnit.pow k).map j).dvd : j
      (w ^ k) ∣ (1 : B))
  let s := 3 * n
  have hle : 3 * n ≤ p ^ s := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨t, he⟩ : ∃ t, p ^ s = t + 3 := ⟨p ^ s - 3, by omega⟩
  obtain ⟨z, ⟨u, hu, hz⟩, H⟩ := tate_bound (p := p) hs hn h l (hle.trans_eq he)
  have hcanc : ∀ a b : O, d' * a = d' * b → z * a = z * b := by
    intro a b hab
    have h' : d'.val * a.val = d'.val * b.val := congrArg Subtype.val hab
    apply Subtype.ext
    change z.val * a.val = z.val * b.val
    rw [hz, mul_assoc, mul_assoc, clear_support hn h l h']
  obtain ⟨D⟩ := data_of_integral p (O)
  have hh := close_power (p := p) (approximate D H hcanc (by omega) s he)
  have hdv := map_dvd (O).subtype hh
  rw [map_pow, map_pow, map_mul, map_natCast, map_pow] at hdv
  have hq' := hq.mem_of_pow_mem _ (hq.mem_of_pow_mem _ (q.mem_of_dvd hdv hd'))
  have hqz : z.val ∈ q := hq.mem_of_pow_mem _ ((hq.mem_or_mem hq').resolve_left hpq)
  rw [hz] at hqz
  exact (hq.mem_or_mem hqz).resolve_left (fun h ↦ hq.ne_top (q.eq_top_of_isUnit_mem h hu))

include p hs in
/-- Projectivity is only required on the generic fibre. -/
theorem swan_etale_tate [Module.Finite A B] [Module.Projective A B] : Algebra.Etale A B :=
  (full_tate p hs).etale (Descent.perfect_residue p)

end ScottishTwenty.Content
end
