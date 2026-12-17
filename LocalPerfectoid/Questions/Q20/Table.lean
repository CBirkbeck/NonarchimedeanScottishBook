module
public import LocalPerfectoid.Questions.Q20.Tower

/-! # Two functions computing projected coefficients at all finite levels -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Node
open ScottishTwenty.Fourier Polynomial
open scoped Classical

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    {cut : ℕ} {D : Data p S} (N : Node D R cut) (Z : Roots p (PadicAlgCl p))

def projectMonomial (n : ℕ) (y : PadicAlgCl p) : R :=
  (N.grow n).proj ((N.grow n).x ^ (Z.code (n + 1) y))

theorem projectMonomial_succ {y : PadicAlgCl p} {n : ℕ}
    (hy : y ∈ H (PadicAlgCl p) p (n + 1)) :
    N.projectMonomial Z (n + 1) y = N.projectMonomial Z n y := by
  let M := N.grow n
  change (M.next (n + 1)).proj ((M.next (n + 1)).x ^ (Z.code (n + 1 + 1) y)) =
    M.proj (M.x ^ Z.code (n + 1) y)
  rw [Z.code_succ hy, pow_mul, M.next_x]
  erw [M.y_pow]
  change (M.next (n + 1)).proj ((M.base M.x) ^ _) = _
  refine Eq.trans ?_ (M.next_base (n + 1) (M.x ^ Z.code (n + 1) y))
  exact congrArg (M.next (n + 1)).proj (map_pow M.base M.x _).symm

def monomialTable (y : PadicAlgCl p) : R :=
  if h : ∃ n : ℕ, y ∈ H (PadicAlgCl p) p (n + 1) then N.projectMonomial Z (Nat.find h) y else 0

theorem monomialTable_eq {y : PadicAlgCl p} {n : ℕ} (hy : y ∈ H (PadicAlgCl p) p (n + 1)) :
    N.monomialTable Z y = N.projectMonomial Z n y := by
  have h : ∃ m : ℕ, y ∈ H (PadicAlgCl p) p (m + 1) := ⟨n, hy⟩
  rw [monomialTable, dite_eq_left h]
  have hmin := Nat.find_min' h hy
  clear hy
  induction n, hmin using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [projectMonomial_succ _ _ (H_mono (Nat.succ_le_succ hk) (Nat.find_spec h)), ih]

variable (α : ℚ_[p] →+* R)

def projectPolynomial (n : ℕ) (P : ℚ_[p][X]) : R :=
  (N.grow n).proj (P.eval₂ ((N.grow n).g.comp α) (N.grow n).x)

theorem projectPolynomial_comp (n : ℕ) (P : ℚ_[p][X]) :
    N.projectPolynomial α (n + 1) (P.comp (X ^ p)) = N.projectPolynomial α n P := by
  let M := N.grow n
  change (M.next (n + 1)).proj
    ((P.comp (X ^ p)).eval₂ ((M.next (n + 1)).g.comp α) (M.next (n + 1)).x) =
    M.proj (P.eval₂ (M.g.comp α) M.x)
  rw [eval₂_comp, eval₂_pow, eval₂_X, M.next_x]
  erw [M.y_pow]
  refine Eq.trans ?_ (M.next_base (n + 1) (P.eval₂ (M.g.comp α) M.x))
  exact congrArg (M.next (n + 1)).proj (P.hom_eval₂ (M.g.comp α) M.base M.x).symm

def represents (z : PadicAlgCl p) (n : ℕ) : Prop :=
  ∃ P : ℚ_[p][X], aeval (Z.root (n + 1)) P = z

def scalarTable (z : PadicAlgCl p) : R :=
  if h : ∃ n : ℕ, represents Z z n then
    N.projectPolynomial α (Nat.find h) (Nat.find_spec h).choose else 0

theorem scalarTable_eq {z : PadicAlgCl p} {n : ℕ} (hz : represents Z z n) :
    ∃ P : ℚ_[p][X], aeval (Z.root (n + 1)) P = z ∧
      N.scalarTable Z α z = N.projectPolynomial α n P := by
  have h : ∃ m : ℕ, represents Z z m := ⟨n, hz⟩
  rw [scalarTable, dite_eq_left h]
  have hmin := Nat.find_min' h hz
  clear hz
  induction n, hmin using Nat.le_induction with
  | base => exact ⟨_, (Nat.find_spec h).choose_spec, rfl⟩
  | succ k hk ih =>
    obtain ⟨P, hP, he⟩ := ih
    refine ⟨P.comp (X ^ p), ?_, ?_⟩
    · rw [aeval_comp, map_pow, aeval_X, Z.compat, hP]
    · rw [projectPolynomial_comp, he]

end ScottishTwenty.Kummer.Node
end
