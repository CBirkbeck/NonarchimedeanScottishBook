module

public import LocalPerfectoid.Shared.SparseAnalytic

@[expose] public section
namespace LocalPerfectoid.Sparse.Coords

variable {p : ℕ} {F : Type*} [NontriviallyNormedField F]

structure UnitNorms (A : Coords F p) : Prop where
  P : ∀ q, InGrid p q → ‖A.P.val q‖ = 1
  Q : ∀ q, InGrid p q → ‖A.Q.val q‖ = 1
  X : ∀ q, InGrid p q → ‖A.X.val q‖ = 1
  Y : ∀ q, InGrid p q → ‖A.Y.val q‖ = 1
  Z : ∀ q, InGrid p q → ‖A.Z.val q‖ = 1

structure Model (A : Coords F p) where
  w : F
  mem : w ∈ A.K
  ne : w ≠ 0
  small : ‖w‖ < 1
  pq : A.P.val 1 + A.Q.val 1 = w ^ 2
  norms : A.UnitNorms
  roots : ∀ x ∈ A.K, ∃ y ∈ A.K, y ^ p = x
  gauss : A.Gauss

variable {A : Coords F p}

theorem Model.param (M : A.Model) : A.hasParameter :=
  ⟨M.w, M.mem, M.ne, M.small⟩

theorem UnitNorms.norm_value (h : A.UnitNorms) (t : Term F) (ht : A.grid t) :
    ‖A.value t‖ = ‖t.c‖ := by
  obtain ⟨_, hm, hn, hi, hj, hd⟩ := ht
  simp only [value, coeff, norm_mul, h.P _ hm, h.Q _ hn, h.X _ hi, h.Y _ hj,
    h.Z _ hd.inGrid, mul_one]

end LocalPerfectoid.Sparse.Coords
