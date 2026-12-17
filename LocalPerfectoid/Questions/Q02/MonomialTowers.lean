module

public import LocalPerfectoid.Questions.Q02.Disc
public import LocalPerfectoid.Questions.Q02.Twist

/-!
# The actual monomial towers on the common circle

For every overlap monomial choose its fresh torus variable. All the
roots of the small coefficient have support below that index. We use
the same compatible roots of p for all monomials.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    (e : GaussMap K M F) {p : ℕ} [Fact p.Prime]

def roots (p : ℕ) (x : M) : ℕ → M
  | 0 => x
  | n + 1 => root p (roots p x n)

theorem roots_circle {x : M} (hx : x ∈ circle p) (n : ℕ) : roots p x n ∈ circle p := by
  induction n with
  | zero => exact hx
  | succ n ih => exact root_circle ih

theorem roots_disc {x : M} (hx : x ∈ disc p) (n : ℕ) : roots p x n ∈ disc p := by
  induction n with
  | zero => exact hx
  | succ n ih => exact root_disc ih

omit [Fact p.Prime] in
theorem roots_support (x : M) (n : ℕ) : (roots p x n).2.2.support ⊆ x.2.2.support := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (root_support _).trans ih

omit [Fact p.Prime] in
theorem earlier_roots (x : M) (n : ℕ) {j : ℕ} (hj : j ∈ (roots p x n).2.2.support) :
    j < fresh x := before_fresh (roots_support _ _ hj)

theorem roots_pow (x : M) (n : ℕ) : p • roots p x (n + 1) = roots p x n :=
  root_pow p _

def monoTower (i : circle p) (n : ℕ) : D e p :=
  z e p ⟨_, roots_circle i.property n⟩

theorem monoTower_pow (i : circle p) (n : ℕ) :
    monoTower e i (n + 1) ^ p = monoTower e i n := by
  apply Subtype.ext
  rw [monoTower, z, monomial_pow]
  exact congrArg e.X (roots_pow i.val n)

theorem monoTower_norm (i : circle p) (n : ℕ) : ‖monoTower e i n‖ = 1 :=
  e.norm_X _

omit [Fact p.Prime] in
theorem neg_mem {x : M} (hx : x ∈ disc p) (hu : x.1 = 0) (hv : x.2.1 = 0) :
    -x ∈ disc p :=
  ⟨⟨hx.1.1.neg, hx.1.2.1.neg, by simp [hv], fun j ↦ (hx.1.2.2.2 j).neg⟩, by simp [hu]⟩

theorem W_root_zero (p i n : ℕ) : (roots p (W i) n).1 = 0 ∧
    (roots p (W i) n).2.1 = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [roots, root, ih.1, ih.2]

def torus (p : ℕ) [Fact p.Prime] (i n : ℕ) : (D e p)ˣ :=
  let m := roots p (W i) n
  let h := roots_disc (W_mem p i) n
  let h' := neg_mem h (W_root_zero p i n).1 (W_root_zero p i n).2
  let a := z e p ⟨m, h.1⟩
  let b := z e p ⟨-m, h'.1⟩
  have he : a * b = 1 := by
    apply Subtype.ext
    change e.X m * e.X (-m) = 1
    rw [← e.X_add, add_neg_cancel, e.X_zero]
  ⟨a, b, he, (mul_comm b a).trans he⟩

theorem torus_norm (p : ℕ) [Fact p.Prime] (i n : ℕ) :
    ‖(torus e p i n : D e p)‖ = 1 := e.norm_X _

theorem torus_pow (i n : ℕ) : torus e p i (n + 1) ^ p = torus e p i n := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact monoTower_pow e (p := p) ⟨W i, (W_mem p i).1⟩ n

def discRoot (p : ℕ) [Fact p.Prime] (i : ℕ) : B e p :=
  monomial e (disc p) ⟨_, roots_disc (W_mem p i) 2⟩

theorem discRoot_norm (p : ℕ) [Fact p.Prime] (i : ℕ) :
    ‖discRoot e p i‖ = 1 := e.norm_X _

theorem discRoot_restrict (i : ℕ) :
    restrict e p (discRoot e p i) = (torus e p i 2 : D e p) := rfl

variable [IsAlgClosed K]

def scalarRoots (K : Type) [NontriviallyNormedField K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] : ℕ → K
  | 0 => p
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (scalarRoots K p n) (Fact.out : p.Prime).pos).choose

theorem scalarRoots_step (K : Type) [NontriviallyNormedField K] [IsAlgClosed K]
    (n : ℕ) : scalarRoots K p (n + 1) ^ p = scalarRoots K p n :=
  (IsAlgClosed.exists_pow_nat_eq _ (Fact.out : p.Prime).pos).choose_spec

theorem scalarRoots_small (hs : ‖(p : K)‖ < 1) (n : ℕ) : ‖scalarRoots K p n‖ < 1 := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    by_contra! hn
    apply ih.not_ge
    rw [← scalarRoots_step K (p := p) n, norm_pow]
    exact one_le_pow₀ hn

theorem uniform_delta (hs : ‖(p : K)‖ < 1) :
    ‖(p : K)‖ ≤ ‖scalarRoots K p 1‖ ∧ ‖scalarRoots K p 1‖ < 1 := by
  have he := scalarRoots_small hs 1
  refine ⟨?_, he⟩
  have h : scalarRoots K p 1 ^ p = (p : K) := scalarRoots_step K 0
  rw [← h, norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) he.le (Fact.out : p.Prime).ne_zero

/-- The first coefficient has norm |p|^(1+1/p). -/
def amplitude (K : Type) [NontriviallyNormedField K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] (n : ℕ) := scalarRoots K p n * scalarRoots K p (n + 1)

def small (i : circle p) : ℕ → D e p
  | 0 => (scalar e (circle p) (amplitude K p 0) * z e p i) ^ p
  | n + 1 => scalar e (circle p) (amplitude K p n) * monoTower e i n

theorem small_one (i : circle p) :
    small e i 1 = scalar e (circle p) (amplitude K p 0) * z e p i := rfl

theorem small_pow (i : circle p) (n : ℕ) : small e i (n + 1) ^ p = small e i n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [small, mul_pow, ← map_pow, amplitude, mul_pow, scalarRoots_step,
      scalarRoots_step, monoTower_pow]
    rfl

theorem small_norm (i : circle p) (n : ℕ) :
    ‖small e i (n + 1)‖ = ‖scalarRoots K p n‖ * ‖scalarRoots K p (n + 1)‖ := by
  rw [small, norm_mul, monoTower_norm, mul_one, ← norm_mul]
  exact e.norm_C _

theorem small_lt (hs : ‖(p : K)‖ < 1) (i : circle p) (n : ℕ) : ‖small e i n‖ < 1 := by
  have h (m : ℕ) : ‖small e i (m + 1)‖ < 1 := by
    rw [small_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (scalarRoots_small hs _).le).trans_lt
      (scalarRoots_small hs _)
  cases n with
  | zero =>
    rw [← small_pow e i 0, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h 0) (Fact.out : p.Prime).ne_zero
  | succ n => exact h n

variable [IsUltrametricDist F] [CompleteSpace F]

theorem concrete_twists (hs : ‖(p : K)‖ < 1) :
    ∃ T : circle p → Twist p (D e p), ∀ i, (T i).w = torus e p (fresh i.val) ∧
      (T i).b = small e i := by
  let := complete e (circle p)
  let := alg e (circle p)
  have hd : ‖(p : D e p)‖ < 1 := by
    rwa [← map_natCast (algebraMap K (D e p)), norm_algebraMap']
  refine Classical.axiomOfChoice (r := fun (i : circle p) (t : Twist p (D e p)) ↦
    t.w = torus e p (fresh i.val) ∧ t.b = small e i) ?_
  intro i
  exact exists_twist (D := D e p) (p := p) Fact.out hd
    (torus e p (fresh i.val)) (small e i) (torus_norm e p _) (small_lt e hs i)
    (torus_pow e (p := p) (fresh i.val)) (small_pow e i)

end ScottishBook.Question02.Toric
end
end
