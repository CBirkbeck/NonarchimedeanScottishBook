module

public import LocalPerfectoid.Questions.Q02.TorusFactors

/-!
# The annulus image and its earlier variables

At a fresh index the chart generators restrict to the changed unit
tower. At an unused index they restrict to the original one. This
verifies the support conditions in Triangular and the generation input
to its density theorem on the actual completed circle.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric.Model
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]
    [IsAlgClosed K] [CompleteSpace K] [IsUltrametricDist F] (A : Model e p)

attribute [local instance] alg Boundary.alg

theorem mem_image (x : circle p) : A.S.m x ∈ A.bd.g.toRingHom.range :=
  ⟨A.bd.gen x, A.bd.g_gen _⟩

theorem assigned_lift (i : circle p) (n : ℕ) :
    ∃ W : A.C, ‖W‖ ≤ 1 ∧ A.bd.g W = (A.S.T i).W n := by
  let x := pos p (code p i) n
  refine ⟨A.bd.gen x, ?_, ?_⟩
  · rw [A.bd.norm_eq, A.bd.g_gen, A.bd.norm, A.bd.outer_gen, A.weight_zero x (pos_height _ _),
      norm_one, max_self]
  · rw [A.bd.g_gen]
    exact (A.S.m_pos _ _).trans (congrArg Units.val (A.S.assigned i n))

theorem assigned_inv (i : circle p) (n : ℕ) :
    (↑((A.S.T i).W n)⁻¹ : D e p) ∈ A.bd.g.toRingHom.range := by
  have h := A.mem_image (neg p (code p i) n)
  rwa [A.S.m_neg, A.S.assigned] at h

/-- Membership follows by erasing one supported variable at a time. -/
theorem monomial_mem {R : Subring (D e p)} (hr : A.bd.g.toRingHom.range ≤ R)
    (x : circle p)
    (hi : ∀ i, code p i ∈ x.val.2.2.support → (A.S.T i).InSubring R) :
    z e p x ∈ R := by
  suffices h : ∀ k, ∀ y : circle p, y.val.2.2.support.card = k →
      (∀ i, code p i ∈ y.val.2.2.support → (A.S.T i).InSubring R) → z e p y ∈ R from
    h _ x rfl hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy hyi
    by_cases h : y.val.2.2.support.Nonempty
    · obtain ⟨j, hj⟩ := h
      have he : z e p (erase y j) ∈ R := by
        apply ih _ _ (erase y j) rfl
        · intro i hi
          rw [erase_support] at hi
          exact hyi _ (Finset.mem_of_mem_erase hi)
        · rw [erase_support, ← hy]; exact Finset.card_erase_lt_of_mem hj
      obtain ⟨n, m, hs⟩ := split_index y hj
      have hw : (torus e p j n : D e p) ∈ R ∧ (↑(torus e p j n)⁻¹ : D e p) ∈ R := by
        by_cases ha : ∃ i, code p i = j
        · obtain ⟨i, rfl⟩ := ha
          have hb := hyi i hj n
          rwa [(A.S.data i).1] at hb
        · have h₁ := hr (A.mem_image (pos p j n))
          have h₂ := hr (A.mem_image (neg p j n))
          rw [A.S.m_pos, A.S.unchanged j n ha] at h₁
          rw [A.S.m_neg, A.S.unchanged j n ha] at h₂
          exact ⟨h₁, h₂⟩
      rcases hs with h | h
      · rw [h, mono_add, z_pow]
        exact R.mul_mem he (R.pow_mem hw.1 _)
      · rw [h, mono_add, z_pow]
        exact R.mul_mem he (R.pow_mem hw.2 _)
    · have he : y.val.2.2 = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
      rw [← A.S.m_base y he]
      exact hr (A.mem_image _)

def triangular : Triangular A.bd.g.toRingHom A.S.T where
  stage := code p
  pos i n := by
    obtain ⟨W, -, hw⟩ := A.assigned_lift i n
    exact ⟨W, hw⟩
  neg := A.assigned_inv
  earlier := by
    intro i R hr hi n
    rw [(A.S.data i).2]
    have hm (l : ℕ) : monoTower e i l ∈ R := by
      apply A.monomial_mem hr
      intro j hj
      exact hi j (earlier_roots i.val l hj)
    cases n with
    | zero => exact R.pow_mem (R.mul_mem (hr ⟨algebraMap K A.C (amplitude K p 0),
        A.bd.g.commutes _⟩) (hm 0)) _
    | succ n =>
      rw [small]
      exact R.mul_mem (hr ⟨algebraMap K A.C (amplitude K p n),
        A.bd.g.commutes (amplitude K p n)⟩) (hm n)

theorem generated (R : Subring (D e p)) (hr : A.bd.g.toRingHom.range ≤ R)
    (hi : ∀ i, (A.S.T i).InSubring R) (j : circle p) : z e p j ∈ R :=
  A.monomial_mem hr j (fun i _ ↦ hi i)

end ScottishBook.Question02.Toric.Model
end
end
