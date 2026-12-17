module

public import LocalPerfectoid.Questions.Q02.Exponents
public import LocalPerfectoid.Questions.Q02.GaussPerfectoid

/-!
# Closed monomial charts in a common complete Gauss field

The disc and the overlap are completions of the corresponding submonoid
algebras, using the same isometric embedding. All coefficient estimates
here are for finite polynomials before passing to the closure.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse AddMonoidAlgebra Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    (e : GaussMap K M F) (S : AddSubmonoid M)

def poly (K : Type) [NontriviallyNormedField K] (S : AddSubmonoid M) :
    Subring (AddMonoidAlgebra K M) where
  carrier := { f | ∀ i, f.coeff i ≠ 0 → i ∈ S }
  zero_mem' := by simp
  one_mem' := by
    intro i hi
    change (single (0 : M) (1 : K)).coeff i ≠ 0 at hi
    rw [coeff_single, Finsupp.single_apply] at hi
    split at hi
    · subst i; exact S.zero_mem
    · contradiction
  neg_mem' := by
    intro f hf i hi
    rw [coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hi
    exact hf i hi
  add_mem' := by
    intro f g hf hg i hi
    by_cases h : f.coeff i = 0
    · rw [coeff_add, Finsupp.add_apply, h, zero_add] at hi
      exact hg i hi
    · exact hf i h
  mul_mem' := by
    intro f g hf hg i hi
    by_contra hh
    apply hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    have h1 := hf j (Finsupp.mem_support_iff.mp hj)
    have h2 := hg k (Finsupp.mem_support_iff.mp hk)
    have hne : j + k ≠ i := fun e ↦ hh (e ▸ S.add_mem h1 h2)
    exact ite_eq_right hne

def finite : Subring F := (poly K S).map e.emb

def chart : Subring F := (finite e S).topologicalClosure

theorem complete [CompleteSpace F] : CompleteSpace (chart e S) :=
  (finite e S).isClosed_topologicalClosure.completeSpace_coe

theorem single_mem {m : M} (hm : m ∈ S) (a : K) :
    e.C a * e.X m ∈ chart e S := by
  rw [← e.single_formula]
  apply (finite e S).le_topologicalClosure
  refine Subring.mem_map.mpr ⟨single m a, ?_, rfl⟩
  intro j hj
  rw [coeff_single, Finsupp.single_apply] at hj
  split at hj
  · subst j; exact hm
  · contradiction

theorem X_mem {m : M} (hm : m ∈ S) : e.X m ∈ chart e S := by
  simpa using single_mem e S hm 1

theorem C_mem (a : K) : e.C a ∈ chart e S := by
  simpa using single_mem e S S.zero_mem a

def scalar : K →+* chart e S := e.C.codRestrict _ (C_mem e S)

abbrev alg : NormedAlgebra K (chart e S) :=
  letI := (scalar e S).toAlgebra
  { norm_smul_le := fun a x ↦ by
      change ‖e.C a * x.val‖ ≤ ‖a‖ * ‖x.val‖
      rw [norm_mul, e.norm_C] }

def monomial (i : S) : chart e S := ⟨e.X i.val, X_mem e S i.property⟩

@[simp] theorem monomial_norm (i : S) : ‖monomial e S i‖ = 1 := e.norm_X _

theorem monomial_pow (i : S) (n : ℕ) :
    ((monomial e S i ^ n : chart e S) : F) = e.X (n • i.val) := by
  change e.X i.val ^ n = e.X (n • i.val)
  rw [GaussMap.X, ← map_pow, single_pow, one_pow]
  rfl

theorem has_roots (p : ℕ) (hr : ∀ m ∈ S, root p m ∈ S) [Fact p.Prime] (i : S) :
    ∃ x : chart e S, x ^ p = monomial e S i := by
  refine ⟨monomial e S ⟨root p i.val, hr i.val i.property⟩, Subtype.ext ?_⟩
  rw [monomial_pow]
  exact congrArg e.X (root_pow p i.val)

theorem family [IsUltrametricDist F] :
    letI := alg e S
    GaussFamily K (monomial e S) := by
  classical
  let := alg e S
  intro x ε hε
  have hx : x.val ∈ closure (finite e S : Set F) := x.property
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx
    ε hε
  by_cases h : ‖x‖ ≤ ε
  · exact ⟨∅, fun _ ↦ 0, by simp, by simpa using h⟩
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hy
  rw [dist_eq_norm] at hxy
  have he := hxy.le
  have hn : ‖e.emb f‖ ≤ ‖x‖ := by
    rw [← sub_sub_cancel x.val (e.emb f)]
    rw [sub_eq_add_neg x.val (x.val - e.emb f)]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le le_rfl (he.trans (le_of_not_ge h))
  let ι : f.coeff.support ↪ S :=
    ⟨fun j ↦ ⟨j.val, hf j.val (Finsupp.mem_support_iff.mp j.property)⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.val) h)⟩
  refine ⟨f.coeff.support.attach.map ι, fun i ↦ f.coeff i.val,
    fun i _ ↦ (e.coeff_le f _).trans hn, ?_⟩
  have hy : ((∑ j ∈ f.coeff.support.attach.map ι, f.coeff j.val • monomial e S j :
      chart e S) : F) = e.emb f := by
    rw [Finset.sum_map, ← (chart e S).subtype_apply, map_sum]
    calc
      _ = ∑ j ∈ f.coeff.support.attach, e.emb (single j.val (f.coeff j.val)) :=
        Finset.sum_congr rfl fun j _ ↦ (e.single_formula _ _).symm
      _ = e.emb f := by
        rw [← map_sum, Finset.sum_attach f.coeff.support (fun j ↦ single j (f.coeff j))]
        exact congrArg e.emb (sum_coeff_single f)
  rw [← hy] at he
  exact he

end ScottishBook.Question02.Toric
end
end
