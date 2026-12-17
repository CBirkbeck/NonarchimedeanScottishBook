module

public import LocalPerfectoid.Questions.Q39.Thick
public import LocalPerfectoid.Questions.Q39.Transfer

/-! # Comparing integral and thickened alternating chart arrays

Divisibility of a differential by a regular scalar can be tested before
passing to cohomology. These arguments use no finiteness of the modules.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick

open scoped nonZeroDivisors
variable {R α β : Type*} [CommRing R] (f : α → R) (h : β → R)
  {π : R} (hp : π ∈ R⁰) {n m : ℕ}

include hp in
theorem cancel {a b : regularAlt f n} (he : π ^ m • a = π ^ m • b) : a = b := by
  apply Subtype.ext
  funext t
  have hw : π ^ m • a.val t = π ^ m • b.val t :=
    congrFun (congrArg Subtype.val he) t
  rw [Algebra.smul_def, Algebra.smul_def, map_pow] at hw
  have hr : IsRegular (algebraMap R (Loc f t) π) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (den f t)) (Loc f t) hp)
  exact (hr.pow m).left hw

variable [Finite α]

def forget (n : ℕ) : closed f (n + 1) →ₗ[R] regularAlt f (n + 1) :=
  Submodule.inclusion inf_le_left

def integralClass (n : ℕ) := (LinearMap.range (coboundary f n)).mkQ

theorem integralClass_zero (x : closed f (n + 2)) :
    integralClass f (n + 1) x = 0 ↔ ∃ y, integralD f n y = forget f (n + 1) x := by
  rw [integralClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y, h⟩ ↦ ⟨y, congrArg (forget f _) h⟩,
    fun ⟨y, h⟩ ↦ ⟨y, Subtype.ext (congrArg (fun z : regularAlt f (n + 2) ↦ z.val) h)⟩⟩

theorem integralD_forget (x : closed f (n + 1)) : integralD f n (forget f n x) = 0 :=
  Subtype.ext x.property.2

include hp in
theorem integral_lift {x : regularAlt f (n + 1)}
    (hx : D f π m n (mk f π m n x) = 0) :
    ∃ z : closed f (n + 2), integralD f n x = π ^ m • forget f (n + 1) z := by
  rw [D_mk, mk_eq_zero] at hx
  obtain ⟨y, hy⟩ := hx
  have h : integralD f (n + 1) y = 0 := by
    apply cancel f hp (m := m)
    rw [smul_zero, ← map_smul, hy]
    exact Subtype.ext (delta_squared f x.property.1)
  exact ⟨⟨y.val, y.property, congrArg Subtype.val h⟩, hy.symm⟩

def reduceCycles (π : R) (m n : ℕ) : closed f (n + 1) →ₗ[R] Z f π m n :=
  ((mk f π m n).comp (forget f n)).codRestrict _ fun x ↦ by
    change D f π m n (mk f π m n (forget f n x)) = 0
    rw [D_mk, integralD_forget, map_zero]

def reduceClass (π : R) (m n : ℕ) : closed f (n + 1) →ₗ[R] H f π m n :=
  (cls f π m n).comp (reduceCycles f π m n)

theorem reduceClass_boundary (π : R) (m n : ℕ) (x : closed f (n + 2))
    (hx : integralClass f (n + 1) x = 0) : reduceClass f π m (n + 1) x = 0 := by
  obtain ⟨y, hy⟩ := (integralClass_zero f x).mp hx
  refine (cls_succ_iff f π m (reduceCycles f π m (n + 1) x)).mpr ⟨mk f π m n y, ?_⟩
  rw [D_mk, hy]
  rfl

theorem correction (N : ℕ) (x : regularAlt f (n + 1)) (z : closed f (n + 2))
    (hz : integralD f n x = π ^ (N + 1) • forget f (n + 1) z)
    (ht : π ^ N • integralClass f (n + 1) z = 0) :
    ∃ u : closed f (n + 1),
      π ^ N • mk f π (N + 1) n x = π ^ N • mk f π (N + 1) n (forget f n u) := by
  rw [← map_smul] at ht
  obtain ⟨y, hy⟩ := (integralClass_zero f _).mp ht
  rw [map_smul] at hy
  let u := x - π • y
  have hc : integralD f n u = 0 := by
    unfold u
    rw [map_sub, map_smul, hy, hz, pow_succ', mul_smul, sub_self]
  refine ⟨⟨u.val, u.property, ?_⟩, ?_⟩
  · exact congrArg Subtype.val hc
  change _ = π ^ N • mk f π (N + 1) n (x - π • y)
  have hm := (mk_eq_zero f π (N + 1) (π ^ (N + 1) • y)).mpr ⟨y, rfl⟩
  rw [pow_succ, map_smul, mul_smul] at hm
  rw [map_sub, map_smul, smul_sub, hm, sub_zero]

include hp in
/-- If a scaled class on a thickening lifts integrally, then the same
scalar kills the divided differential in integral cohomology. -/
theorem kills_of_lift (w : R) (x : regularAlt f (n + 1)) (z : closed f (n + 2))
    (hz : integralD f n x = π ^ m • forget f (n + 1) z) (t : Z f π m n)
    (ht : t.val = mk f π m n x) (u : closed f (n + 1))
    (he : w • cls f π m n t = reduceClass f π m n u) :
    w • integralClass f (n + 1) z = 0 := by
  have step (y : regularAlt f (n + 1)) (hy : integralD f n y = 0)
      (h : mk f π m n y = mk f π m n (w • x)) :
      w • integralClass f (n + 1) z = 0 := by
    have hd : mk f π m n (w • x - y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨a, ha⟩ := (mk_eq_zero f π m _).mp hd
    rw [← map_smul, integralClass_zero]
    refine ⟨a, cancel f hp (m := m) ?_⟩
    rw [← map_smul, ha, map_sub, map_smul, hy, sub_zero, hz, map_smul, smul_comm]
  have he' : cls f π m n (w • t - reduceCycles f π m n u) = 0 := by
    rw [map_sub, map_smul, he]
    exact sub_self _
  cases n with
  | zero =>
    have heq := sub_eq_zero.mp ((cls_zero_iff f π m _).mp he')
    apply step (forget f 0 u) (integralD_forget f u)
    rw [map_smul, ← ht]
    exact congrArg (fun s : Z f π m 0 ↦ s.val) heq.symm
  | succ n =>
    obtain ⟨y, hy⟩ := (cls_succ_iff f π m _).mp he'
    obtain ⟨b, rfl⟩ := (multiples f π m n).mkQ_surjective y
    refine step (integralD f n b + forget f _ u) ?_ ?_
    · rw [map_add, integralD_forget, add_zero]
      exact Subtype.ext (delta_squared f b.property.1)
    rw [map_add, map_smul, ← ht, ← D_mk, hy]
    exact sub_add_cancel _ _

variable [Finite β]

theorem pull_reduce (π : R) (m : ℕ) (u : closed f (n + 1)) :
    pullClasses f h π m n (reduceClass f π m n u) =
      reduceClass (combine f h) π m n (restrictCycles f h _ u) := rfl

theorem pull_integralClass (z : closed f (n + 1)) :
    restrictClasses f h n (integralClass f n z) =
      integralClass (combine f h) n (restrictCycles f h _ z) := rfl

theorem pull_forget (z : closed f (n + 1)) :
    integralPull f h n (forget f n z) = forget (combine f h) n (restrictCycles f h _ z) := rfl

end ScottishThirtyNine.Charts.Thick
end
