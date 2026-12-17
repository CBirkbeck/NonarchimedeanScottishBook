module

public import LocalPerfectoid.Questions.Q39.Cohomology

/-! # The denominator colimit is the alternating Čech cohomology of the charts -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)
open Module.DirectLimit

def advance (k m n : ℕ) (h : m ≤ n) : cycles f m k →ₗ[R] cycles f n k :=
  ((raiseBy f (n - m) k).comp (cycles f m k).subtype).codRestrict (cycles f n k) (by
    intro x
    change raiseBy f (n - m) k x.val ∈ cycles f n k
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    refine ⟨raise_terms f x.property.1 a, ?_⟩
    apply LinearMap.mem_ker.mpr
    rw [raise_diff, LinearMap.mem_ker.mp x.property.2, map_zero])

theorem advance_add (m n : ℕ) (x : cycles f m k) :
    (advance f k m (m + n) (Nat.le_add_right _ _) x).val = raiseBy f n _ x.val := by
  change raiseBy f (m + n - m) _ _ = _
  rw [Nat.add_sub_cancel_left]
  rfl

def step (k m n : ℕ) (h : m ≤ n) : Level f k m →ₗ[R] Level f k n :=
  (LinearMap.range (boundaries f m k)).mapQ (LinearMap.range (boundaries f n k))
    (advance f (k + 1) m n h) (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨⟨_, raise_terms f y.property a⟩, Subtype.ext ?_⟩
      rw [advance_add]
      exact raise_diff f m a y.val)

theorem step_mk (k m n : ℕ) (h : m ≤ n) (x : cycles f m (k + 1)) :
    step f k m n h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (advance f (k + 1) m n h x) := rfl

instance directed (k : ℕ) : DirectedSystem (Level f k) (step f k · · ·) where
  map_self := by
    intro i x
    obtain ⟨y, rfl⟩ := (LinearMap.range (boundaries f i k)).mkQ_surjective x
    rw [Submodule.mkQ_apply, step_mk]
    congr 1
    apply Subtype.ext
    change raiseBy f (i - i) _ y.val = y.val
    funext t
    rw [raise_apply, Nat.sub_self, pow_zero, one_mul]
  map_map := by
    intro l j i hij hjl x
    obtain ⟨y, rfl⟩ := (LinearMap.range (boundaries f i k)).mkQ_surjective x
    rw [Submodule.mkQ_apply, step_mk, step_mk, step_mk]
    congr 1
    apply Subtype.ext
    change raiseBy f (l - j) _ (raiseBy f (j - i) _ y.val) = raiseBy f (l - i) _ y.val
    rw [raise_add, show j - i + (l - j) = l - i by omega]

variable [Finite α]

def comparison (k : ℕ) : Module.DirectLimit (Level f k) (step f k) →ₗ[R] H f k :=
  lift R ℕ (Level f k) (step f k) (realizeClass f k) (by
    intro i j hij x
    obtain ⟨y, rfl⟩ := (LinearMap.range (boundaries f i k)).mkQ_surjective x
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Submodule.mkQ_apply, step_mk, realizeClass, Submodule.mapQ_apply,
      realizeClass, Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    change fraction f (i + a) (advance f _ _ _ _ y).val = fraction f i y.val
    rw [advance_add, raise_fraction])

theorem comparison_mk (k m : ℕ) (x : cycles f m (k + 1)) :
    comparison f k (of R ℕ _ (step f k) m (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (realize f (k + 1) m x) := by
  rw [comparison, lift_of]
  rfl

theorem comparison_bijective (k : ℕ) : Function.Bijective (comparison f k) := by
  constructor
  · let : AddCommGroup (Module.DirectLimit (Level f k) (step f k)) :=
      Module.DirectLimit.addCommGroup (Level f k) (step f k)
    intro u v huv
    apply sub_eq_zero.mp
    have hx : comparison f k (u - v) = 0 := by rw [map_sub, huv, sub_self]
    generalize u - v = x at hx ⊢
    obtain ⟨m, y, rfl⟩ := exists_of x
    obtain ⟨z, rfl⟩ := (LinearMap.range (boundaries f m k)).mkQ_surjective y
    rw [Submodule.mkQ_apply, comparison_mk, Submodule.Quotient.mk_eq_zero, boundary_mem] at hx
    obtain ⟨n, b, hb, he⟩ := (boundary_iff f m z.val).mp hx
    rw [Submodule.mkQ_apply, ← of_f (j := m + n) (hij := Nat.le_add_right _ _), step_mk]
    suffices h : (Submodule.Quotient.mk (advance f _ m (m + n) (Nat.le_add_right _ _) z)
        : Level f k (m + n)) = 0 by rw [h, map_zero]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    rw [advance_add]
    exact he
  intro x
  obtain ⟨z, rfl⟩ := (LinearMap.range (coboundary f k)).mkQ_surjective x
  obtain ⟨m, y, hy, he⟩ := (cocycle_iff f z.val).mp
    ⟨z.property.1.1, z.property.1.2, z.property.2⟩
  refine ⟨of R ℕ _ (step f k) m (Submodule.Quotient.mk ⟨y, hy⟩), ?_⟩
  rw [comparison_mk, Submodule.mkQ_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext he)

/-- No stabilization bound, no noetherianity, and no regularity condition
on the generators are needed for this isomorphism. -/
def denominatorEquiv (k : ℕ) :
    Module.DirectLimit (Level f k) (step f k) ≃ₗ[R] H f k :=
  LinearEquiv.ofBijective _ (comparison_bijective f k)

end ScottishThirtyNine.Charts
end
