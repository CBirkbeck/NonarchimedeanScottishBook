module

public import LocalPerfectoid.Questions.Q02.GridUnits

/-!
# The inner boundary monomials after substitution

Index a monomial by its original overlap exponent. Thus (a,b) on the
overlap corresponds to (a+b,b) on the annulus. Each changed monomial is
the original one times a residue-one unit.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

structure ChangeSystem (e : GaussMap K M F) (p : ℕ) [Fact p.Prime] [IsAlgClosed K] where
  T : circle p → Twist p (D e p)
  data : ∀ i, (T i).w = torus e p (fresh i.val) ∧ (T i).b = small e i

omit [Fact p.Prime] in
theorem mono_add (e : GaussMap K M F) (x y : circle p) :
    z e p (x + y) = z e p x * z e p y := Subtype.ext (e.X_add x.val y.val)

theorem mono_zero (e : GaussMap K M F) (p : ℕ) : z e p 0 = 1 :=
  Subtype.ext e.X_zero

def code (p : ℕ) : circle p ↪ ℕ := ⟨fun x ↦ fresh x.val,
  fun _ _ h ↦ Subtype.ext (fresh.injective h)⟩

namespace ChangeSystem
variable [IsAlgClosed K] (S : ChangeSystem e p)

/-- The ratio W/w on one assigned variable. -/
def ratio (i : circle p) : Chain p (D e p)ˣ where
  x n := (S.T i).W n * ((S.T i).w n)⁻¹
  pow n := by rw [mul_pow, inv_pow, (S.T i).Wp, (S.T i).wp]

open scoped Classical in
def atIndex (j : ℕ) : Chain p (D e p)ˣ :=
  if h : ∃ i, code p i = j then S.ratio h.choose else ⟨fun _ ↦ 1, fun _ ↦ one_pow _⟩

theorem at_assigned (i : circle p) : S.atIndex (code p i) = S.ratio i := by
  have h : ∃ j, code p j = code p i := ⟨i, rfl⟩
  rw [atIndex, dite_eq_left h, (code p).injective h.choose_spec]

theorem at_other (j : ℕ) (h : ¬∃ i, code p i = j) (n : ℕ) : (S.atIndex j).x n = 1 := by
  rw [atIndex, dite_eq_right h]

def factor (x : circle p) : (D e p)ˣ :=
  ∏ j ∈ x.val.2.2.support, (S.atIndex j).atGrid (x.val.2.2 j)

def m (x : circle p) : D e p := z e p x * S.factor x

theorem factor_on (x : circle p) {s : Finset ℕ} (hs : x.val.2.2.support ⊆ s) :
    S.factor x = ∏ j ∈ s, (S.atIndex j).atGrid (x.val.2.2 j) := by
  apply Finset.prod_subset hs
  intro j _ hj
  rw [Finsupp.notMem_support_iff.mp hj, Chain.zero]

theorem factor_add (x y : circle p) : S.factor (x + y) = S.factor x * S.factor y := by
  let a := x.val.2.2
  let b := y.val.2.2
  let s := a.support ∪ b.support
  have hs : (x + y).val.2.2.support ⊆ s := Finsupp.support_add
  rw [S.factor_on (x + y) hs, S.factor_on x (show _ ⊆ s from Finset.subset_union_left),
    S.factor_on y (show _ ⊆ s from Finset.subset_union_right), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ (S.atIndex j).add (x.property.2.2.2 j)
    (y.property.2.2.2 j)

theorem m_add (x y : circle p) : S.m (x + y) = S.m x * S.m y := by
  rw [m, S.factor_add, Units.val_mul, mono_add, mul_mul_mul_comm, m, m]

theorem m_base (x : circle p) (h : x.val.2.2 = 0) : S.m x = z e p x := by
  simp [m, factor, h]

theorem m_zero : S.m 0 = 1 := (S.m_base 0 rfl).trans (mono_zero e p)

theorem m_pow (x : circle p) (n : ℕ) : S.m (n • x) = (S.m x) ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, S.m_zero]
  | succ n ih => rw [succ_nsmul, S.m_add, ih, pow_succ]

theorem m_root (x : circle p) : S.m ⟨_, root_circle x.property⟩ ^ p = S.m x := by
  rw [← S.m_pow]
  exact congrArg S.m (Subtype.ext (root_pow p x.val))

variable [IsUltrametricDist F]

theorem ratio_near (hs : ‖(p : K)‖ < 1) (i : circle p) (n : ℕ) : Near ((S.ratio i).x n) := by
  let := alg e (circle p)
  have hd : ‖(p : D e p)‖ < 1 := by
    rwa [← map_natCast (algebraMap K (D e p)), norm_algebraMap']
  let a := correction p (S.T i).w (S.T i).b n
  have ha : ‖a‖ < 1 := (correction_norm p (S.T i).wn _ _).trans_lt ((S.T i).bn n)
  apply lt_of_le_of_lt _ (max_lt hd ha)
  apply triangle (y := 1 - a) (((S.T i).err n).trans (le_max_left _ _))
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  exact le_max_right _ _

theorem index_near (hs : ‖(p : K)‖ < 1) (j n : ℕ) : Near ((S.atIndex j).x n) := by
  by_cases h : ∃ i, code p i = j
  · obtain ⟨i, rfl⟩ := h
    rw [S.at_assigned]
    exact S.ratio_near hs i n
  rw [S.at_other j h]
  exact Near.one

theorem factor_near (hs : ‖(p : K)‖ < 1) (x : circle p) : Near (S.factor x) := by
  apply Near.prod
  intro j _
  obtain ⟨n, k, hk⟩ := x.property.2.2.2 j
  rw [(S.atIndex j).spec hk]
  exact (S.index_near hs j n).zpow k

theorem near (hs : ‖(p : K)‖ < 1) (x : circle p) : ‖S.m x - z e p x‖ < 1 := by
  rw [m, ← mul_sub_one, norm_mul, z, monomial_norm, one_mul]
  exact S.factor_near hs x

theorem norm_m (hs : ‖(p : K)‖ < 1) (x : circle p) : ‖S.m x‖ = 1 := by
  rw [m, norm_mul, (S.factor_near hs x).norm, mul_one]
  exact monomial_norm _ _ _

end ChangeSystem
end ScottishBook.Question02.Toric
end
end
