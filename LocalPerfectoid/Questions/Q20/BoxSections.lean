module
public import LocalPerfectoid.Questions.Q20.BoxBound
public import LocalPerfectoid.Questions.Q20.BoundaryMap

/-! # Integral sections on the shells and their boundary values -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology

variable {A B : Type} [NormedCommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] {E : ℕ → Type} [∀ i, NormedCommRing (E i)]
    (h : ∀ i, ‖(1 : E i)‖ ≤ 1) (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ))
    (f : ∀ i, B →+* E i) (hf : ∀ i a, ‖f i (algebraMap A B a)‖ ≤ ‖a‖)

namespace Box

/-- Restriction to the bounded product. The coefficient ring alone
has a norm, with no topology required on the integral algebra. -/
def sections : B →+* Box E h where
  toFun b := ofFn h (fun i ↦ f i b)
    (bounded_family h hp f hf (Algebra.IsIntegral.isIntegral b)).choose_spec
  map_zero' := by apply Box.ext; intro i; rw [eval_ofFn, map_zero, map_zero]
  map_one' := by apply Box.ext; intro i; rw [eval_ofFn, map_one, map_one]
  map_add' := by
    intro x y
    apply Box.ext
    intro i
    rw [eval_ofFn, map_add, map_add, eval_ofFn, eval_ofFn]
  map_mul' := by
    intro x y
    apply Box.ext
    intro i
    rw [eval_ofFn, map_mul, map_mul, eval_ofFn, eval_ofFn]

@[simp] theorem eval_sections (i : ℕ) (x : B) :
    eval i (sections h hp f hf x) = f i x := rfl

theorem sections_le (a : A) :
    ‖sections h hp f hf (algebraMap A B a)‖ ≤ ‖a‖ :=
  norm_le fun i ↦ hf i a

theorem sections_continuous : Continuous ((sections h hp f hf).comp (algebraMap A B)) :=
  contract_continuous _ (sections_le h hp f hf)

end Box

namespace Corona

def sections : B →+* Corona E h := red.comp (Box.sections h hp f hf)

theorem sections_apply (x : B) :
    sections h hp f hf x = red (Box.sections h hp f hf x) := rfl

theorem sections_zero (x : B) :
    sections h hp f hf x = 0 ↔ Tendsto (fun i ↦ ‖f i x‖) atTop (𝓝 0) :=
  red_zero

theorem sections_kill (d : A)
    (hd : Tendsto (fun i ↦ ‖f i (algebraMap A B d)‖) atTop (𝓝 0)) :
    sections h hp f hf (algebraMap A B d) = 0 :=
  (sections_zero h hp f hf _).mpr hd

variable [∀ i, IsUltrametricDist (E i)]

theorem sections_le (a : A) :
    ‖sections h hp f hf (algebraMap A B a)‖ ≤ ‖a‖ :=
  (Ideal.Quotient.norm_mk_le _ _).trans (Box.sections_le h hp f hf a)

theorem sections_continuous : Continuous ((sections h hp f hf).comp (algebraMap A B)) :=
  contract_continuous _ (sections_le h hp f hf)

end Corona

end ScottishTwenty.Shell
end
