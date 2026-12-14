module
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionBranch

/-!
# Counting the directions at a nonarchimedean disc
The closed ball is partitioned by open balls of the same radius. To bound
a difference of root counts from below we need only the finitely many
directions of denominator roots and any marked directions.
-/
@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction
namespace Paths

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {a : K} {r : ℝ} {S D : Finset K}
open scoped Classical

noncomputable def cnt (m : Multiset K) (a : K) (r : ℝ) :=
  m.countP (fun b ↦ dist a b ≤ r)

noncomputable def inside (m : Multiset K) (a : K) (r : ℝ) :=
  m.countP (fun b ↦ dist a b < r)

def Separate (r : ℝ) (S : Finset K) := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r ≤ dist a b

omit [IsUltrametricDist K] in
theorem separated_cover (hr : 0 < r) (hs : Separate r S) (hd : S ⊆ D) :
    ∃ U : Finset K, S ⊆ U ∧ U ⊆ D ∧ Separate r U ∧ ∀ x ∈ D, ∃ y ∈ U, dist y x < r := by
  let F := D.powerset.filter fun U ↦ S ⊆ U ∧ Separate r U
  obtain ⟨U,hU,hmax⟩ := F.exists_max_image Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hd, Finset.Subset.refl _, hs⟩⟩
  obtain ⟨hu,hsu,hsep⟩ := Finset.mem_filter.mp hU
  have hud := Finset.mem_powerset.mp hu
  refine ⟨U,hsu,hud,hsep,fun x hx ↦ ?_⟩
  by_contra! h
  have hn : x ∉ U := fun h' ↦ hr.not_ge (by simpa using h x h')
  have h' : Separate r (insert x U) := by
    intro y hy z hz hne
    rcases Finset.mem_insert.mp hy with rfl|hy1 <;>
      rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (hne rfl).elim
    · rw [dist_comm]; exact h _ hz
    · exact h _ hy1
    · exact hsep _ hy1 _ hz hne
  have hle := hmax (insert x U) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hud),
      hsu.trans (Finset.subset_insert _ _),h'⟩)
  rw [Finset.card_insert_of_notMem hn] at hle
  exact (Nat.not_succ_le_self _) hle

private theorem direction (hs : Separate r S) (x y : K) (hy : y ∈ S) (hyx : dist y x < r) :
    (∑ z ∈ S, if dist z x < r then 1 else 0 : ℕ) = 1 := by
  rw [Finset.sum_eq_single_of_mem y hy, ite_eq_left hyx]
  intro z hz hzy
  refine ite_eq_right (fun hz' ↦ (hs _ hz _ hy hzy).not_gt ?_)
  exact (IsUltrametricDist.dist_triangle_max z x y).trans_lt
    (max_lt hz' (by rwa [dist_comm]))

theorem count_le (hs : Separate r S) (hl : ∀ x ∈ S, dist a x ≤ r) (m : Multiset K) :
    ∑ x ∈ S, inside m x r ≤ cnt m a r := by
  induction m using Multiset.induction_on with
  | empty => simp [inside,cnt]
  | cons b l ih =>
    unfold inside cnt at *
    simp only [Multiset.countP_cons, Finset.sum_add_distrib]
    refine Nat.add_le_add ih ?_
    by_cases hh : ∃ y ∈ S, dist y b < r
    · obtain ⟨y,hy,hyb⟩ := hh
      have h := (IsUltrametricDist.dist_triangle_max a y b).trans (max_le (hl _ hy) hyb.le)
      rw [direction hs _ _ hy hyb, ite_eq_left h]
    · push Not at hh
      rw [Finset.sum_eq_zero (fun y hy ↦ ite_eq_right (hh _ hy).not_gt)]
      exact Nat.zero_le _

theorem count_ge (hs : Separate r S) (m : Multiset K)
    (hc : ∀ b ∈ m, dist a b ≤ r → ∃ y ∈ S, dist y b < r) :
    cnt m a r ≤ ∑ x ∈ S, inside m x r := by
  induction m using Multiset.induction_on with
  | empty => simp [inside,cnt]
  | cons b l ih =>
    have hh := ih (fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx))
    unfold inside cnt at *
    simp only [Multiset.countP_cons, Finset.sum_add_distrib]
    refine Nat.add_le_add hh ?_
    split
    next h =>
      obtain ⟨y,hy,hyb⟩ := hc b (Multiset.mem_cons_self _ _) h
      rw [direction hs _ _ hy hyb]
    next => exact Nat.zero_le _

/-- If all the pole directions have nonnegative inward order, the
outward order dominates the sum over any chosen distinct directions. -/
theorem count_out (p q : Multiset K) (hr : 0 < r)
    (hs : Separate r S) (hl : ∀ x ∈ S, dist a x ≤ r)
    (h : ∀ x ∈ q, dist a x ≤ r → inside q x r ≤ inside p x r)
    {n : K → ℕ} (hn : ∀ x ∈ S, inside q x r + n x ≤ inside p x r) :
    cnt q a r + ∑ x ∈ S, n x ≤ cnt p a r := by
  let D := S ∪ q.toFinset.filter (fun x ↦ dist a x ≤ r)
  obtain ⟨U,hsu,hud,hu,hc⟩ := separated_cover hr hs (show S ⊆ D from Finset.subset_union_left)
  have hq : cnt q a r ≤ ∑ x ∈ U, inside q x r :=
    count_ge hu q fun x hx hax ↦ hc x (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx,hax⟩))
  have hm : ∀ x ∈ U, dist a x ≤ r := by
    intro x hx
    rcases Finset.mem_union.mp (hud hx) with hxs|hxd
    · exact hl x hxs
    · exact (Finset.mem_filter.mp hxd).2
  have he : ∑ x ∈ S, n x = ∑ x ∈ U, if x ∈ S then n x else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsu]
  rw [he]
  refine (Nat.add_le_add_right hq _).trans (le_trans ?_ (count_le hu hm p))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  split
  next hxs => exact hn x hxs
  next hxs =>
    have hxf := (Finset.mem_union.mp (hud hx)).resolve_left hxs
    exact (Nat.add_zero _).le.trans
      (h x (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hxf).1) (hm x hx))
end Paths
end LocalPerfectoid.ScottishBook.Obstruction
