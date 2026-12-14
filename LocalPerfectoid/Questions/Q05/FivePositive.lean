module

public import LocalPerfectoid.Questions.Q05.FiveChart
public import LocalPerfectoid.Questions.Q05.FiveModelNagata
public import LocalPerfectoid.Questions.Q05.FiveJapanese

@[expose] public section

namespace ScottishFive
open scoped nonZeroDivisors
open ScottishNine

variable {B : Type*} [CommRing B]

def tail (g : ℕ → B) (N i : ℕ) : branches (RingHom.id B) g →+* B :=
  branch (RingHom.id B) g (N+i)

theorem split_at (g : ℕ → B) (N : ℕ) :
    SplitData (truncation g N) (tail g N) (center g N) (fun i ↦ g (N+i)) where
  joint := by
    intro x hx hi
    apply Subtype.ext
    refine Prod.ext (congrArg (fun z ↦ z.val.1) hx) ?_
    funext i
    by_cases h : i < N
    · have hh := congrArg (fun z ↦ z.val.2 i) hx
      change (if i < N then x.val.2 i else x.val.1) = 0 at hh
      rwa [ite_eq_left h] at hh
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      exact hi j
  supported := by
    intro x
    refine ⟨fun i ↦ x.property.1 (N+i), ?_⟩
    exact x.property.2.preimage (f := fun i ↦ N+i) (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
  diagonal := fun a ↦ ⟨inclusion g N a, truncation_inclusion g N a,
    fun i ↦ a.property.2 (N+i) (Nat.le_add_right _ _)⟩
  spike := by
    intro i
    refine ⟨spike g (N+i), truncation_spike g (Nat.le_add_right _ _), fun j ↦ ?_⟩
    change (if N+i=N+j then g (N+j) else 0) = _
    simp only [Nat.add_right_inj]
  center_surj := by
    intro a
    refine ⟨⟨(a, fun _ ↦ a), ⟨fun i ↦ ?_, ?_⟩, fun _ _ ↦ rfl⟩, rfl⟩
    · change g i ∣ a - a
      simp
    · change {i : ℕ | a ≠ a}.Finite
      simp

theorem exists_truncation (g : ℕ → B) (T : Finset (branches (RingHom.id B) g))
    (s : branches (RingHom.id B) g) : ∃ N : ℕ,
    (∀ i, tail g N i s = center g N (truncation g N s)) ∧
    (∀ t ∈ T, ∀ i, tail g N i t = center g N (truncation g N t)) := by
  classical
  have h := (insert s T).finite_toSet.biUnion (fun x _ ↦ x.property.2)
  obtain ⟨N, hN⟩ := h.bddAbove
  have htail (t : branches (RingHom.id B) g) (ht : t ∈ insert s T) (i : ℕ) :
      tail g (N+1) i t = center g (N+1) (truncation g (N+1) t) := by
    by_contra hne
    have : N+1+i ≤ N := hN (Set.mem_iUnion₂.mpr ⟨t, ht, hne⟩)
    omega
  exact ⟨N+1, htail _ (Finset.mem_insert_self ..),
    fun t ht ↦ htail _ (Finset.mem_insert_of_mem ht)⟩

/-- Every rational model over the infinite branch algebra is controlled.
The finite head can depend on the presentation. -/
theorem five_positive [IsDomain B] [Algebra.FiniteType ℤ B] (p : ℕ)
    (hp : (p : B) ∈ nonZeroDivisors B) (g : ℕ → B)
    (hg : Pairwise fun i j ↦ IsCoprime
      (Ideal.Quotient.mk (Ideal.span {(p : B)}) (g i))
      (Ideal.Quotient.mk (Ideal.span {(p : B)}) (g j)))
    (T : Finset (branches (RingHom.id B) g)) (s : branches (RingHom.id B) g) :
    Controlled p (chart T s) := by
  classical
  have : TauCeti.Ring.IsUniversallyJapanese ℤ := int_universallyJapanese
  obtain ⟨N, hs, ht⟩ := exists_truncation g T s
  let U := (T.image (truncation g N)).image (center g N)
  let r := center g N (truncation g N s)
  have : Algebra.FiniteType ℤ (chart U r) := chart_finiteType U r
  have : IsNoetherianRing (chart U r) := Algebra.FiniteType.isNoetherianRing ℤ _
  apply ((split_at g N).on_chart T s hs ht).controlled
  refine controlled_branches _ _ (chart_nonZeroDivisors U r p hp) ?_
    (controlled_chart _ _ p (trunc_nonZeroDivisors g N p hp)) (controlled_chart U r p hp)
  intro i j hij
  exact pairwise_transfer (gen U r) hg (show N+i ≠ N+j from by omega)

end ScottishFive
