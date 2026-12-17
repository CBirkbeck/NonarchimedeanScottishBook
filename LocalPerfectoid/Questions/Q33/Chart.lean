module
public import LocalPerfectoid.Questions.Q33.Filtration
public import LocalPerfectoid.Questions.Q33.Cover

/-! # Pairs of rational charts with controlled extra numerators

The denominators are included among the numerators. Consequently on each side
the ordinary product of the two finite sets presents the intersection, and
the multiplicative estimate for extra numerators applies unchanged.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open scoped Classical Pointwise

variable {A C : Type} [CommRing A] [TopologicalSpace A] [CommRing C] [TopologicalSpace C]
  {Ap : Subring A} {Cp : Subring C}

/-- A presentation downstairs and one over it, including the estimate needed
to transport the projection to their completed rational localizations. -/
structure Chart (P : PairOfDefinition A) (Q : PairOfDefinition C) (e : A →+* C)
    (W : Opens (spa Ap)) (V : Opens (spa Cp)) where
  T : Finset A
  M : Finset C
  s : A
  hT : IsOpen (Ideal.span (T : Set A) : Set A)
  hM : IsOpen (Ideal.span (M : Set C) : Set C)
  hW : spaBasicOpen Ap T s = W
  hV : spaBasicOpen Cp M (e s) = V
  sub : ∀ a ∈ T, e a ∈ M
  control : Controlled P Q e T M
  mem : s ∈ T

namespace Chart
variable {P : PairOfDefinition A} {Q : PairOfDefinition C} {e : A →+* C}
  {W W' : Opens (spa Ap)} {V V' : Opens (spa Cp)}
  (c : Chart P Q e W V) (d : Chart P Q e W' V')

lemma mem' : e c.s ∈ c.M := c.sub c.s c.mem

lemma product_basic (Ap : Subring A) {T U : Finset A} {s r : A}
    (hs : s ∈ T) (hr : r ∈ U) :
    spaBasicOpen Ap (T * U) (s * r) = spaBasicOpen Ap T s ⊓ spaBasicOpen Ap U r := by
  have h := rationalSubset_inter Ap T U s r
  rw [Finset.insert_eq_of_mem hs, Finset.insert_eq_of_mem hr] at h
  apply Opens.ext
  apply Set.ext
  intro y
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_spaBasicOpen, ← h]

variable [IsTopologicalRing A] [IsTopologicalRing C]

/-- Product presentations of the two intersections. -/
def inf : Chart P Q e (W ⊓ W') (V ⊓ V') where
  T := c.T * d.T
  M := c.M * d.M
  s := c.s * d.s
  hT := by rw [Finset.coe_mul]; exact P.isOpen_span_mul c.hT d.hT
  hM := by rw [Finset.coe_mul]; exact Q.isOpen_span_mul c.hM d.hM
  hW := by rw [product_basic Ap c.mem d.mem, c.hW, d.hW]
  hV := by rw [map_mul, product_basic Cp c.mem' d.mem', c.hV, d.hV]
  sub := by
    intro a ha
    obtain ⟨b, hb, z, hz, rfl⟩ := Finset.mem_mul.mp ha
    rw [map_mul]
    exact Finset.mul_mem_mul (c.sub _ hb) (d.sub _ hz)
  control := by
    rw [Finset.coe_mul, Finset.coe_mul]
    exact Controlled.mul P Q e c.control d.control
  mem := Finset.mul_mem_mul c.mem d.mem

@[simp] theorem inf_T : (c.inf d).T = c.T * d.T := rfl
@[simp] theorem inf_M : (c.inf d).M = c.M * d.M := rfl
@[simp] theorem inf_s : (c.inf d).s = c.s * d.s := rfl

end Chart
end ScottishThirtyThree
end
