module

public import LocalPerfectoid.Shared.SparseAnalytic
public import TauCeti.Algebra.MonoidAlgebra.GaussNorm
public import TauCeti.Algebra.Order.AbsoluteValue.FractionRing
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Tactic.Ring

/-!
# Gauss fields for the sparse construction

A group algebra with its multiplicative Gauss norm embeds in a complete
nontrivially normed field. We use the fraction field and complete it, keeping
track of the coefficient estimates on the original finite sums.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse
noncomputable section

open AddMonoidAlgebra UniformSpace

/-- A field realization of a monoid algebra with its unit Gauss norm. -/
structure GaussMap (K M F : Type) [NontriviallyNormedField K] [AddCommMonoid M]
    [NontriviallyNormedField F] where
  emb : AddMonoidAlgebra K M →+* F
  norm_eq : ∀ x, ‖emb x‖ = gaussNorm (NormedField.toAbsoluteValue K) x

namespace GaussMap

variable {K M F : Type} [NontriviallyNormedField K] [AddCommMonoid M]
    [NontriviallyNormedField F] (g : GaussMap K M F)

/-- The initial field sits isometrically in the Gauss field. -/
def C : K →+* F := g.emb.comp singleZeroRingHom

/-- A pure monomial with coefficient one. -/
def X (m : M) : F := g.emb (single m 1)

theorem single_formula (m : M) (a : K) : g.emb (single m a) = g.C a * g.X m := by
  change _ = g.emb (single 0 a) * g.emb (single m 1)
  rw [← map_mul, single_mul_single, zero_add, mul_one]

@[simp] theorem norm_C (a : K) : ‖g.C a‖ = ‖a‖ := by
  change ‖g.emb (single 0 a)‖ = _
  rw [g.norm_eq, gaussNorm_single]
  rfl

@[simp] theorem norm_X (m : M) : ‖g.X m‖ = 1 := by
  rw [X, g.norm_eq, gaussNorm_single, map_one]

@[simp] theorem X_zero : g.X 0 = 1 := g.emb.map_one

theorem X_add (m n : M) : g.X (m+n) = g.X m * g.X n := by
  rw [X, X, X, ← map_mul, single_mul_single, one_mul]

theorem coeff_le (f : AddMonoidAlgebra K M) (m : M) :
    ‖f.coeff m‖ ≤ ‖g.emb f‖ := by
  rw [g.norm_eq]
  exact le_gaussNorm (NormedField.toAbsoluteValue K) f m

/-- Extracting a coefficient is contractive on arbitrary sums, including
those in which different terms have the same exponent. -/
theorem list_norm_le {T : Type*} (l : List T) (x y : T → F) (a : M)
    (h : ∀ t ∈ l, ∃ f : AddMonoidAlgebra K M, g.emb f = y t ∧ g.C (f.coeff a) = x t) :
    ‖(l.map x).sum‖ ≤ ‖(l.map y).sum‖ := by
  have ht : ∃ f : AddMonoidAlgebra K M,
      g.emb f = (l.map y).sum ∧ g.C (f.coeff a) = (l.map x).sum := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons t ts ih =>
      obtain ⟨f, hf, hf'⟩ := h t (by simp)
      obtain ⟨r, hr, hr'⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      exact ⟨f+r, by simp [hf, hf', hr, hr']⟩
  obtain ⟨f, hf, hf'⟩ := ht
  rw [← hf, ← hf', norm_C]
  exact g.coeff_le _ _

/-- Expand `c P^m (u - P^j)^n` as a polynomial in fractional powers of P.
Its constant coefficient is zero if m is positive and c u^n otherwise.
The induction keeps the positive shift visible, avoiding any denominator
bounds or assumptions on the characteristic. -/
theorem expand (g : GaussMap K ℚ F) (c u : K) {m j : ℚ}
    (hm : 0 ≤ m) (hj : 0 < j) (n : ℕ) :
    ∃ f : AddMonoidAlgebra K ℚ, g.emb f = g.C c * g.X m * (g.C u - g.X j) ^ n ∧
      f.coeff 0 = if m = 0 then c * u ^ n else 0 := by
  induction n generalizing m c with
  | zero =>
    refine ⟨single m c, ?_, ?_⟩
    · rw [pow_zero, mul_one, g.single_formula]
    · rw [coeff_single, Finsupp.single_apply, pow_zero, mul_one]
  | succ n ih =>
    have h : 0 < m + j := add_pos_of_nonneg_of_pos hm hj
    obtain ⟨f, hf, hf'⟩ := ih (c * u) hm
    obtain ⟨r, hr, hr'⟩ := ih c h.le
    refine ⟨f - r, ?_, ?_⟩
    · rw [map_sub, hf, hr, map_mul, X_add, pow_succ]
      ring
    · rw [coeff_sub, Finsupp.sub_apply, hf', hr', ite_eq_right h.ne', sub_zero]
      split <;> ring

private theorem complete [IsUltrametricDist F] (g : GaussMap K M F) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : CompleteSpace L), Nonempty (GaussMap K M L) := by
  let : NontriviallyNormedField (Completion F) :=
    .mk (by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm F
      exact ⟨x, by rwa [Completion.norm_coe]⟩)
  have : IsUltrametricDist (Completion F) := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_le <;> fun_prop
    | ih x y =>
      simpa only [← Completion.coe_add, Completion.norm_coe] using
        IsUltrametricDist.norm_add_le_max x y
  refine ⟨Completion F, inferInstance, inferInstance, inferInstance,
    ⟨Completion.coeRingHom.comp g.emb, ?_⟩⟩
  intro x
  change ‖(↑(g.emb x) : Completion F)‖ = _
  rw [Completion.norm_coe, g.norm_eq]

/-- Passing to a fraction field and then completing retains the Gauss formula. -/
theorem exists_complete (K M : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [AddCommMonoid M] [UniqueSums M] :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : CompleteSpace L), Nonempty (GaussMap K M L) := by
  let v := NormedField.toAbsoluteValue K
  have hv : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm (R := K)
  let R := AddMonoidAlgebra K M
  let : IsAbsoluteValue (gaussNorm v : R → ℝ) := gaussNorm_isAbsoluteValue hv
  let w := IsAbsoluteValue.toAbsoluteValue (gaussNorm v : R → ℝ)
  have hw : IsNonarchimedean w := isNonarchimedean_gaussNorm v hv
  let E := FractionRing R
  let u := TauCeti.fractionRingAbsoluteValue E w
  let : NormedField E := u.toNormedField
  have he (x : R) : ‖algebraMap R E x‖ = gaussNorm v x :=
    TauCeti.fractionRingAbsoluteValue_algebraMap E w x
  let : NontriviallyNormedField E := .mk (by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
    refine ⟨algebraMap R E (single 0 a), ?_⟩
    rw [he, gaussNorm_single]
    exact ha)
  have : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (TauCeti.isNonarchimedean_fractionRingAbsoluteValue E w hw)
  exact complete (F := E) (K := K) (M := M) ⟨algebraMap R E, he⟩

end GaussMap
end
end LocalPerfectoid.Sparse
