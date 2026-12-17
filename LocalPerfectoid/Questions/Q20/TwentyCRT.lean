module

public import LocalPerfectoid.Questions.Q20.TwentyAdvance
import Mathlib.Tactic.Ring

/-!
# Bounded interpolation of approximate congruences

The cost of a binary ideal splitting is fixed in units of the chosen parameter.
Choosing that parameter sufficiently deep in a compatible root system lets us
absorb the cost of finitely many splittings, even in mixed characteristic.
-/

@[expose] public section
open Set Filter Topology
namespace ScottishTwenty.Collision.RootLattice
variable {A ι : Type} [CommRing A] {p : ℕ} {D : RootLattice A p}
variable [UniformSpace A] [IsTopologicalRing A]

/-- A small simultaneous solution of a compatible family of congruences. -/
theorem Adic.crt (hd : D.Adic) (hf : D.OneDigit) (L : LatticeProperties A)
    (J : ι → Ideal A) (hj : ∀ i, closedRadical (J i)) (x : ι → A)
    (hcomp : ∀ i j, x i - x j ∈ J i ⊔ J j)
    (s : Finset ι) (n : ℕ)
    (hx : ∀ i, ∃ c, D.E (n + s.card * loss p) c ∧ c - x i ∈ J i) :
    ∃ a, D.E n a ∧ ∀ i ∈ s, a - x i ∈ J i := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨0, ⟨0, D.S.zero_mem, (mul_zero _).symm⟩, by simp⟩
  | @insert k s hk ih =>
    rw [Finset.card_insert_of_notMem hk, Nat.succ_mul, ← add_assoc, add_right_comm] at hx
    obtain ⟨b, hb, hb'⟩ := ih (n + loss p) hx
    obtain ⟨c, hc, hc'⟩ := hx k
    let I := s.inf J
    have hi : closedRadical I := closedRadical_finset s J hj
    have hm : c - b ∈ I ⊔ J k := by
      apply (L.sums _ _ hi.1 hi.2 (hj k).1 (hj k).2).2
      rw [Ideal.radical_eq_sInf]
      apply Ideal.mem_sInf.mpr
      rintro q ⟨he, hq⟩
      have hqk : J k ≤ q := le_sup_right.trans he
      obtain ⟨i, his, hqi⟩ := hq.inf_le'.mp (show s.inf J ≤ q from le_sup_left.trans he)
      have h : x k - x i ∈ q := sup_le hqk hqi (hcomp k i)
      convert q.sub_mem (q.add_mem (hqk hc') h) (hqi (hb' i his)) using 1
      ring
    obtain ⟨u, hu, hue, hu'⟩ := hd.small_split (hf.lifts hi.2) (hf.lifts (hj k).2)
      ((hc.down (Nat.le_add_right _ _)).sub hb) hm
    refine ⟨b + u, (hb.down (Nat.le_add_right _ _)).add hue, fun i his ↦ ?_⟩
    rcases Finset.mem_insert.mp his with rfl | his
    · convert (J i).add_mem hu' hc' using 1
      ring
    · convert (J i).add_mem (hb' i his) (Submodule.mem_finsetInf.mp hu i his) using 1
      ring

variable [Fintype ι]

def cost (ι : Type) [Fintype ι] (p : ℕ) := Fintype.card ι * loss p

/-- Replace approximately compatible values by exactly compatible ones. -/
theorem Adic.interpolate (hd : D.Adic) (hf : D.OneDigit) (L : LatticeProperties A)
    (K : ι → ι → Ideal A) (hk : ∀ i j, closedRadical (K i j))
    (hsymm : ∀ i j, K i j = K j i)
    (htri : ∀ i j k, K i j ≤ K i k ⊔ K j k)
    (z : ι → A) (s : Finset ι) (n : ℕ)
    (hz : ∀ i j, ∃ c, D.E (n + s.card * cost ι p) c ∧ c - (z i - z j) ∈ K i j) :
    ∃ y : ι → A, (∀ i ∈ s, D.E n (y i - z i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, y i - y j ∈ K i j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨z, by simp, by simp⟩
  | @insert k s hks ih =>
    rw [Finset.card_insert_of_notMem hks, Nat.succ_mul, ← add_assoc, add_right_comm] at hz
    obtain ⟨y, hy, hy'⟩ := ih (n + cost ι p) hz
    let x := fun i ↦ if i ∈ s then y i - z k else 0
    let J := fun i ↦ if i ∈ s then K i k else ⊤
    have hj (i) : closedRadical (J i) := by
      unfold J
      split
      · exact hk _ _
      · exact ⟨by simp, le_top⟩
    have hx (i j) : x i - x j ∈ J i ⊔ J j := by
      by_cases hi : i ∈ s <;> by_cases hj' : j ∈ s <;>
        simp [x, J, hi, hj', sub_sub_sub_cancel_right]
      exact htri i j k (hy' i hi j hj')
    have hn : n + s.card * loss p ≤ n + cost ι p :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ _)) _
    have hc (i) : ∃ c, D.E (n + s.card * loss p) c ∧ c - x i ∈ J i := by
      by_cases hi : i ∈ s
      · obtain ⟨c, hc, hc'⟩ := hz i k
        refine ⟨_, ((hy i hi).down hn).add (hc.down (hn.trans (Nat.le_add_right _ _))), ?_⟩
        simp only [x, J, ite_eq_left hi]
        convert hc' using 1
        ring
      · exact ⟨0, ⟨0, D.S.zero_mem, (mul_zero _).symm⟩, by simp [J, hi]⟩
    obtain ⟨u, hu, hu'⟩ := hd.crt hf L J hj x hx s n hc
    let w := fun i ↦ if i = k then z k + u else y i
    have hwi (i) (hi : i ∈ s) : w i = y i := ite_eq_right (by rintro rfl; contradiction)
    have hwk : w k = z k + u := ite_eq_left rfl
    have hdiff (i) (hi : i ∈ s) : w k - w i ∈ K i k := by
      rw [hwk, hwi i hi]
      have h := hu' i hi
      simp only [J, x, ite_eq_left hi] at h
      convert h using 1
      ring
    refine ⟨w, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [hwk, add_sub_cancel_left]
      · rw [hwi i hi]
        exact (hy i hi).down (Nat.le_add_right _ _)
    · intro i hi j hj'
      rcases Finset.mem_insert.mp hi with rfl | him <;> rcases Finset.mem_insert.mp hj' with rfl | hj'
      · simp
      · rw [hsymm]; exact hdiff _ hj'
      · simpa only [neg_sub] using (K i j).neg_mem (hdiff _ him)
      · rw [hwi _ him, hwi _ hj']
        exact hy' _ him _ hj'

end ScottishTwenty.Collision.RootLattice

namespace ScottishTwenty.Collision.RootLattice
variable {A ι : Type} [CommRing A] {p : ℕ} {D F : RootLattice A p}
variable [UniformSpace A] [IsTopologicalRing A] [Fintype ι]

omit [UniformSpace A] [IsTopologicalRing A] in
theorem E.refine {m n : ℕ} {x : A} (h : F.E n x)
    (hS : D.S = F.S) (ht : D.t ^ m = F.t) : D.E (m * n) x := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, hS.symm ▸ hz, by rw [pow_mul, ht]⟩

/-- A p-th root of a bounded tuple preserving the radical collision conditions
of that tuple. The precision after interpolation is measured at the finer scale. -/
theorem compatible_root (hd : D.Adic) (hf : D.OneDigit)
    (hF : F.OneDigit) (hS : D.S = F.S) {m : ℕ} (ht : D.t ^ m = F.t)
    (hm : p + Fintype.card ι * cost ι p ≤ m * p)
    (L : LatticeProperties A) (x : ι → A) (hx : ∀ i, x i ∈ D.S) :
    ∃ y : ι → A, (∀ i, y i ∈ D.S) ∧ (∀ i, D.E (p * p) (x i - y i ^ p)) ∧
      ∀ i j, y i - y j ∈ (Ideal.span {x i - x j}).radical := by
  let X := fun i (_ : Unit) ↦ x i
  let K := fun i j ↦ (equations X i j).radical.closure
  have eqn (i j) : equations X i j = Ideal.span {x i - x j} := by
    simp [equations, X]
  have hsymm (i j) : K i j = K j i := by unfold K; rw [equations_symm]
  have htri (i j k) : K i j ≤ K i k ⊔ K j k := L.triangle (equations_triangle X i j k)
  have hx' (i) : x i ∈ F.S := hS ▸ hx i
  choose z hz _ he using fun i ↦ (hF.lifts (I := ⊤) le_top) _ (hx' i) Submodule.mem_top
  have hbase (i j) : ∃ c, D.E (p + (Finset.univ : Finset ι).card * cost ι p) c ∧ c - (z i - z j) ∈
    K i j := by
    have hmem : x i - x j ∈ K i j := by
      unfold K
      rw [eqn]
      exact subset_closure (Ideal.le_radical (Ideal.mem_span_singleton_self _))
    obtain ⟨b, hb, hbi, hb'⟩ := (hF.lifts (L.closed (equations X i j)).2) _
      (F.S.sub_mem (hx' i) (hx' j)) hmem
    have he' : F.E (p * p) (x i - x j - (z i - z j) ^ p) := by
      apply E.trans _ (frob_sub (hz i) (hz j))
      convert (he i).sub (he j) using 1
      ring
    have hclose : F.E p ((z i - z j) - b) := by
      apply close_roots (F.S.sub_mem (hz i) (hz j)) hb
      simpa only [sub_sub_sub_cancel_left] using hb'.sub he'
    refine ⟨_, (hclose.refine hS ht).down hm, ?_⟩
    simpa only [sub_right_comm, sub_self, zero_sub] using
      (show (z i - z j) - b - (z i - z j) ∈ K i j by
        rw [sub_right_comm, sub_self, zero_sub]; exact (K i j).neg_mem hbi)
  obtain ⟨w, hw, hw'⟩ := hd.interpolate hf L K (fun _ _ ↦ L.closed _) hsymm htri z
    Finset.univ p hbase
  have hn : {a : A | D.E p a} ∈ 𝓝 (0 : A) := hd.mem_iff.mpr ⟨p, trivial, Set.Subset.rfl⟩
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp hn
  obtain ⟨y, hy, hy'⟩ := root_approximation_of_lattice L X w
    (fun i j ↦ hw' i (Finset.mem_univ _) j (Finset.mem_univ _)) U ho h0
  have hdiff (i) : D.E p (y i - z i) := E.trans (hU (hy' i)) (hw i (Finset.mem_univ _))
  have hzs (i) : z i ∈ D.S := hS.symm ▸ hz i
  have hys (i) : y i ∈ D.S := by
    simpa only [sub_add_cancel] using D.S.add_mem (hdiff i).mem (hzs i)
  refine ⟨y, hys, fun i ↦ ?_, fun i j ↦ by rw [← eqn]; exact hy i j⟩
  have hp : p ≤ m * p := (Nat.le_add_right _ _).trans hm
  have he'' : D.E (p * p) (x i - z i ^ p) := by
    apply ((he i).refine hS ht).down
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hp
  have hyz : D.E (p * p) (y i ^ p - z i ^ p) := by
    simpa only [sub_add_cancel] using
      (frob_sub (hys i) (hzs i)).add ((hdiff i).power p)
  convert he''.sub hyz using 1
  ring

end ScottishTwenty.Collision.RootLattice
