module
public import LocalPerfectoid.Questions.Q20.SylowAny
public import LocalPerfectoid.Questions.Q20.NormDepth

/-! # Testing only prime-to-p orbits -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [hp : Fact p.Prime] {A B G : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hi : Injective (algebraMap A B))
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

theorem deep_roots {R : Type} [CommRing R] {d : R} {m : ℕ}
    (hs : ∀ x : R, ∃ y, d ∣ x - y ^ m)
    (x : R) (n : ℕ) : ∃ y, d ∣ x - y ^ (m ^ n) := by
  induction n with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := hs z
    refine ⟨y,?_⟩
    rw [pow_succ',pow_mul]
    simpa only [sub_add_sub_cancel] using
      dvd_add hz (hy.trans (sub_dvd_pow_sub_pow z (y ^ m) (m ^ n)))

include hi hs in
/-- For arbitrary groups it suffices to test the existence of one deep
root of each Sylow-fixed element. These roots need not be invariant. -/
theorem perfectoid_iff_sylow_roots (P : Sylow p G) (v : PseudoUniformizerRoots p A) :
    PerfectoidCompletion B w p hw ↔
      ∀ x : T, (∀ g : (P : Subgroup G), g • x.val = x.val) →
        ∃ y : T, parameter B (v.rootPB 0)^p ∣ x - y^(p^((Nat.card G).factorization p+1)) := by
  constructor
  · intro h x _
    exact deep_roots ((completion_iff_roots w hw (v.rootPB 0)
      (by rw [v.coe_rootPB]; exact v.isPseudoUniformizer_root 0)
      (v.rootPB_pow_dvd 0)).mp h) x _
  intro h
  let H := (P : Subgroup G)
  let k := (Nat.card G).factorization p
  let _ := Fintype.ofFinite H
  have hk : Fintype.card H = p^k := Nat.card_eq_fintype_card.symm.trans P.card_eq_multiplicity
  apply (perfectoid_iff_sylow hi hs w hw P).mpr
  apply completion_of_surjective _ w hw (v.rootPB k)
    (by rw [v.coe_rootPB]; exact v.isPseudoUniformizer_root k) (v.rootPB_pow_dvd k)
  intro x
  obtain ⟨y,hy⟩ := h (plusMap (A := A) (B := B) H x) x.val.property
  exact fixed_norm_root H k hk v x y hy

include hi hs in
/-- A conjugation-independent criterion. Only integral elements with
prime-to-p orbit cardinality need deep lifts in the full integral lattice. -/
theorem perfectoid_iff_prime_orbits (v : PseudoUniformizerRoots p A) :
    PerfectoidCompletion B w p hw ↔
      ∀ x : T, ¬ p ∣ (MulAction.orbit G x.val).ncard →
        ∃ y : T, parameter B (v.rootPB 0)^p ∣ x - y^(p^((Nat.card G).factorization p+1)) := by
  constructor
  · intro h x _
    exact deep_roots ((completion_iff_roots w hw (v.rootPB 0)
      (by rw [v.coe_rootPB]; exact v.isPseudoUniformizer_root 0)
      (v.rootPB_pow_dvd 0)).mp h) x _
  intro h
  let P : Sylow p G := Classical.choice inferInstance
  apply (perfectoid_iff_sylow_roots hi hs w hw P v).mpr
  intro x hx
  have hm : (P : Subgroup G) ≤ MulAction.stabilizer G x.val :=
    fun g hg ↦ hx (⟨g,hg⟩ : (P : Subgroup G))
  apply h x
  rw [←MulAction.index_stabilizer]
  exact fun h ↦ P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hm))

end ScottishTwenty.Solvable
end
