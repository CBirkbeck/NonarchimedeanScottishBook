module

public import LocalPerfectoid.Questions.Q02.Grading

/-!
# Earlier variables have weight zero

An assigned variable is a limit computed using only its own original
tower and lower variables. To include negative exponents we also check
that a unit congruent to one has its inverse in the same closed subring.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

attribute [local instance] alg

open Filter Topology

theorem inverse_near {R : Type} [NormedCommRing R] (Z : Subring R)
    (hc : IsClosed (Z : Set R)) {u : Rˣ} (hu : Near u) (h : (u:R) ∈ Z) :
    (↑u⁻¹ : R) ∈ Z := by
  have hn : ‖(1:R) - u‖ < 1 := by rw [norm_sub_rev]; exact hu
  let a := (1:R) - u
  have ha := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have hl : Tendsto (fun n : ℕ => (1-a^n)*(↑u⁻¹:R)) atTop (𝓝 (↑u⁻¹:R)) := by
    simpa only [sub_zero,one_mul] using
      ((tendsto_const_nhds (x := (1:R))).sub ha).mul (tendsto_const_nhds (x := (↑u⁻¹:R)))
  apply hc.mem_of_tendsto hl
  apply Eventually.of_forall
  intro n
  change (1-a^n)*(↑u⁻¹:R) ∈ Z
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 1-a^(n+1) = 1-a^n + a^n * u by rw [pow_succ]; unfold a; ring,
      add_mul,mul_assoc,Units.mul_inv,mul_one]
    exact Z.add_mem ih (Z.pow_mem (Z.sub_mem Z.one_mem h) _)

theorem zpow_near {R : Type} [NormedCommRing R] (Z : Subring R)
    (hc : IsClosed (Z : Set R)) {u : Rˣ} (hu : Near u) (h : (u:R) ∈ Z) (k : ℤ) :
    (↑(u^k) : R) ∈ Z := by
  cases k with
  | ofNat n => simpa using Z.pow_mem h n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]
    exact Z.pow_mem (inverse_near Z hc hu h) _

omit [Fact p.Prime] in
theorem neutral_scalar (e : GaussMap K M F) (p j : ℕ) (a : K) :
    scalar e (circle p) a ∈ neutral e p j := by
  have h := (piece e p j 0).smul_mem a (piece_one e p j)
  rw [Algebra.smul_def,mul_one] at h
  exact h

namespace ChangeSystem
variable [IsAlgClosed K] (S : ChangeSystem e p)

theorem neutral_b (i : circle p) {j : ℕ} (hj : code p i ≤ j) (n : ℕ) :
    (S.T i).b n ∈ neutral e p j := by
  let Z := neutral e p j
  have hm (l : ℕ) : monoTower e i l ∈ Z := by
    apply piece_z
    exact Finsupp.notMem_support_iff.mp (fun h => hj.not_gt (earlier_roots i.val l h))
  rw [(S.data i).2]
  cases n with
  | zero =>
    have hp : (p:D e p) ∈ Z := by
      rw [← map_natCast (scalar e (circle p))]
      exact neutral_scalar e p j _
    exact Z.pow_mem (Z.mul_mem hp (hm 0)) _
  | succ n =>
    rw [small]
    exact Z.mul_mem (neutral_scalar e p j _) (hm n)

theorem neutral_ratio (i : circle p) {j : ℕ} (hj : code p i < j) (n : ℕ) :
    ((S.ratio i).x n : D e p) ∈ neutral e p j := by
  let Z := neutral e p j
  have hw (m : ℕ) : ((S.T i).w m : D e p) ∈ Z := by
    rw [(S.data i).1]
    exact piece_z (pos p (code p i) m) (by simp [pos_val,hj.ne'])
  have hv (m : ℕ) : (↑((S.T i).w m)⁻¹ : D e p) ∈ Z := by
    rw [(S.data i).1]
    exact piece_z (neg p (code p i) m) (by simp [neg_val,hj.ne'])
  refine Z.mul_mem ?_ (hv n)
  apply (closed_neutral e p j).mem_of_tendsto ((S.T i).lim n)
  apply Eventually.of_forall
  intro m
  exact Z.mul_mem (hw n) (Z.pow_mem (Z.sub_mem Z.one_mem
    (Z.mul_mem (S.neutral_b i hj.le (n+m)) (Z.pow_mem (hv (n+m)) p))) _)

variable [IsUltrametricDist F]

theorem neutral_m (hs : ‖(p:K)‖ < 1) (x : circle p) {j : ℕ}
    (hz : x.val.2.2 j = 0)
    (hl : ∀ i, code p i ∈ x.val.2.2.support → code p i < j) :
    S.m x ∈ neutral e p j := by
  let Z := neutral e p j
  refine Z.mul_mem (piece_z x hz) ?_
  change (Units.coeHom (D e p)) (S.factor x) ∈ Z
  rw [factor,map_prod]
  apply Z.prod_mem
  intro k hk
  obtain ⟨n,m,hm⟩ := x.property.2.2.2 k
  rw [(S.atIndex k).spec hm]
  apply zpow_near Z (closed_neutral e p j) (S.index_near hs k n)
  by_cases h : ∃ i, code p i = k
  · obtain ⟨i,rfl⟩ := h
    rw [S.at_assigned]
    exact S.neutral_ratio i (hl i hk) n
  rw [S.at_other k h]
  exact Z.one_mem

end ChangeSystem

end ScottishBook.Question02.Toric
end
end
