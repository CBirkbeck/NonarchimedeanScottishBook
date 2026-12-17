module
public import LocalPerfectoid.Questions.Q39.Pointwise
public import LocalPerfectoid.Questions.Q39.Thick

/-! # Successive product refinements

A permutation of a list acts on integral and thickened Čech cohomology.
Reassociating the indices of a triple product carries the two successive
pullbacks to the pullback by one product list. In particular, a class that
vanishes after successive refinements already passes the single-list test.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β γ : Type*} [CommRing R] {k m : ℕ}

namespace Reindex
variable {f : α → R} {g : β → R} (u : β ≃ α) (h : ∀ b, g b = f (u b))

include h in
theorem den_eq (t : Fin k → β) : den g t = den f (u ∘ t) := by
  simp only [den, h, Function.comp_apply]

include h in
theorem ideal_eq : ideal g = ideal f := by
  have he : g = f ∘ u := funext h
  rw [he, ideal, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

def mapLoc (t : Fin k → β) : Loc f (u ∘ t) →+* Loc g t :=
  Away.lift _ (Away.isUnit_of_dvd (den g t) (S := Loc g t) (dvd_of_eq (den_eq u h t).symm))

theorem base (t : Fin k → β) (a : R) :
    mapLoc u h t (algebraMap R _ a) = algebraMap R _ a :=
  Away.lift_eq _ _ _

def sections (k : ℕ) : Sections f k →ₗ[R] Sections g k where
  toFun z t := mapLoc u h t (z (u ∘ t))
  map_add' _ _ := by funext t; exact map_add _ _ _
  map_smul' _ _ := by
    funext t
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply, map_mul, base]

theorem sections_fraction (m : ℕ) (x : Cochains R α k) :
    sections u h k (fraction f m x) = fraction g m (pull u (fun _ ↦ 1) k x) := by
  symm
  refine (eq_iff ..).mpr (fun t ↦ ?_)
  have he := congrArg (mapLoc u h t) (spec f m x (u ∘ t))
  rw [map_mul, map_pow, base, base] at he
  rw [congrArg (algebraMap R (Loc g t)) (den_eq u h t)]
  simp only [pull_apply, Finset.prod_const_one, one_mul]
  exact he

variable [Finite α]

theorem sections_mem {z : Sections f k} (hz : z ∈ regularAlt f k) :
    sections u h k z ∈ regularAlt g k := by
  obtain ⟨m, x, hx, rfl⟩ := (alternating_iff f z).mp hz
  rw [sections_fraction]
  refine ⟨regular_fraction g ?_, alternating_fraction g m (hx.1.pullback ..)⟩
  rw [ideal_eq u h]
  intro t
  simpa only [pull_apply, Finset.prod_const_one, one_mul] using hx.2 (u ∘ t)

theorem delta_sections {z : Sections f k} (hz : z ∈ regularAlt f k) :
    delta g (sections u h k z) = sections u h (k + 1) (delta f z) := by
  obtain ⟨m, x, _, rfl⟩ := (alternating_iff f z).mp hz
  rw [sections_fraction, delta_fraction, delta_fraction, sections_fraction]
  exact congrArg (fraction g m)
    (differential_pull u (fun _ ↦ 1) (fun a ↦ f a ^ m) (fun b ↦ g b ^ m)
      (fun b ↦ by rw [h, mul_one]) x)

def arrays (k : ℕ) : regularAlt f k →ₗ[R] regularAlt g k :=
  ((sections u h k).comp (regularAlt f k).subtype).codRestrict _
    (fun x ↦ sections_mem u h x.property)

def cocycles (k : ℕ) : closed f k →ₗ[R] closed g k :=
  ((sections u h k).comp (closed f k).subtype).codRestrict _ (by
    intro x
    refine ⟨sections_mem u h x.property.1, ?_⟩
    change delta g (sections u h k x.val) = 0
    rw [delta_sections u h x.property.1, show delta f _ = 0 from x.property.2, map_zero])

variable [Finite β]

def classes (k : ℕ) : H f k →ₗ[R] H g k :=
  (LinearMap.range (coboundary f k)).mapQ (LinearMap.range (coboundary g k))
    (cocycles u h (k + 1)) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨arrays u h k y, Subtype.ext (delta_sections u h y.property)⟩)

include h in
omit [CommRing R] [Finite α] [Finite β] in
theorem reverse (a : α) : f a = g (u.symm a) := by rw [h, u.apply_symm_apply]

omit [Finite β] in
theorem sections_left {z : Sections f k} (hz : z ∈ regularAlt f k) :
    sections u.symm (reverse u h) k (sections u h k z) = z := by
  obtain ⟨m, x, _, rfl⟩ := (alternating_iff f z).mp hz
  rw [sections_fraction, sections_fraction]
  apply congrArg (fraction f m)
  funext t
  simp only [pull_apply, Finset.prod_const_one, one_mul, ← Function.comp_assoc,
    Equiv.self_comp_symm, Function.id_comp]

theorem classes_left (x : H f k) :
    classes u.symm (reverse u h) k (classes u h k x) = x := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (coboundary f k)).mkQ_surjective x
  exact congrArg (LinearMap.range (coboundary f k)).mkQ
    (show cocycles u.symm (reverse u h) _ (cocycles u h _ z) = z from
      Subtype.ext (sections_left u h z.property.1))

def thickTerms (π : R) (m n : ℕ) : Thick.C f π m n →ₗ[R] Thick.C g π m n :=
  Thick.induced f g π m (arrays u h (n + 1))

omit [Finite β] in
theorem thickTerms_mk (π : R) (m n : ℕ) (z : regularAlt f (n + 1)) :
    thickTerms u h π m n (Thick.mk f π m n z) =
      Thick.mk g π m n (arrays u h (n + 1) z) := rfl

theorem thickTerms_D (π : R) (m n : ℕ) (x : Thick.C f π m n) :
    Thick.D g π m n (thickTerms u h π m n x) =
      thickTerms u h π m (n + 1) (Thick.D f π m n x) := by
  obtain ⟨z, rfl⟩ := (Thick.multiples f π m n).mkQ_surjective x
  exact congrArg (Thick.mk g π m (n + 1))
    (show Thick.integralD g n (arrays u h _ z) =
      arrays u h _ (Thick.integralD f n z) from Subtype.ext (delta_sections u h z.property))

def thickCycles (π : R) (m n : ℕ) : Thick.Z f π m n →ₗ[R] Thick.Z g π m n :=
  ((thickTerms u h π m n).comp (Thick.Z f π m n).subtype).codRestrict _ (by
    intro x
    change Thick.D g π m n (thickTerms u h π m n x.val) = 0
    rw [thickTerms_D, show Thick.D f _ _ _ _ = 0 from x.property, map_zero])

def thickClasses (π : R) (m n : ℕ) : Thick.H f π m n →ₗ[R] Thick.H g π m n :=
  (Thick.boundaries f π m n).mapQ (Thick.boundaries g π m n) (thickCycles u h π m n) (by
    cases n with
    | zero => rw [Thick.boundaries]; exact bot_le
    | succ n =>
      rw [Thick.boundaries, Thick.boundaries]
      rintro _ ⟨x, rfl⟩
      exact ⟨thickTerms u h π m n x, Subtype.ext (thickTerms_D u h π m n x)⟩)

theorem thickTerms_left (π : R) (m n : ℕ) (x : Thick.C f π m n) :
    thickTerms u.symm (reverse u h) π m n (thickTerms u h π m n x) = x := by
  obtain ⟨z, rfl⟩ := (Thick.multiples f π m n).mkQ_surjective x
  exact congrArg (Thick.mk f π m n)
    (show arrays u.symm (reverse u h) _ (arrays u h _ z) = z from
      Subtype.ext (sections_left u h z.property))

theorem thickClasses_left (π : R) (m n : ℕ) (x : Thick.H f π m n) :
    thickClasses u.symm (reverse u h) π m n (thickClasses u h π m n x) = x := by
  obtain ⟨z, rfl⟩ := (Thick.boundaries f π m n).mkQ_surjective x
  exact congrArg (Thick.cls f π m n)
    (show thickCycles u.symm (reverse u h) π m n (thickCycles u h π m n z) = z from
      Subtype.ext (thickTerms_left u h π m n z.val))

end Reindex

section Successive
variable (f : α → R) (h : β → R) (g : γ → R)

theorem combine_assoc (a : α × β × γ) :
    combine f (combine h g) a = combine (combine f h) g ((Equiv.prodAssoc α β γ).symm a) :=
  (mul_assoc _ _ _).symm

theorem productPull_assoc (m : ℕ) (x : Cochains R α k) :
    pull (Equiv.prodAssoc α β γ).symm (fun _ ↦ 1) k
      (productPull (combine f h) g m m k (productPull f h m m k x)) =
      productPull f (combine h g) m m k x := by
  funext t
  simp only [productPull, pull_apply, Function.comp_apply, Equiv.prodAssoc_symm_apply,
    Finset.prod_const_one, Nat.sub_self, pow_zero, one_mul, combine, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc, mul_comm (∏ i, g (t i).2.2 ^ m)]
  rfl

variable [Finite α] [Finite β] [Finite γ]

omit [Finite β] [Finite γ] in
theorem restriction_assoc {z : Sections f k} (hz : z ∈ regularAlt f k) :
    Reindex.sections _ (combine_assoc f h g) k
      (restriction (combine f h) g k (restriction f h k z)) =
      restriction f (combine h g) k z := by
  obtain ⟨b, y, _, rfl⟩ := (alternating_iff f z).mp hz
  rw [restriction_fraction f h (le_refl b),
    restriction_fraction (combine f h) g (le_refl b),
    Reindex.sections_fraction, productPull_assoc, restriction_fraction f _ (le_refl b)]

theorem restrictClasses_assoc (x : H f k) :
    Reindex.classes _ (combine_assoc f h g) k
      (restrictClasses (combine f h) g k (restrictClasses f h k x)) =
      restrictClasses f (combine h g) k x := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (coboundary f k)).mkQ_surjective x
  exact congrArg (LinearMap.range (coboundary (combine f (combine h g)) k)).mkQ
    (show Reindex.cocycles _ (combine_assoc f h g) _
      (restrictCycles (combine f h) g _ (restrictCycles f h _ z)) =
      restrictCycles f (combine h g) _ z from Subtype.ext (restriction_assoc f h g z.property.1))

theorem successive_zero_iff (x : H f k) :
    restrictClasses (combine f h) g k (restrictClasses f h k x) = 0 ↔
      restrictClasses f (combine h g) k x = 0 := by
  rw [← restrictClasses_assoc]
  constructor
  · intro hz
    rw [hz, map_zero]
  intro hz
  rw [← Reindex.classes_left _ (combine_assoc f h g)
    (restrictClasses (combine f h) g k (restrictClasses f h k x)), hz, map_zero]

namespace Thick

variable (π : R)

theorem pull_assoc (x : C f π m k) :
    Reindex.thickTerms _ (combine_assoc f h g) π m k
      (pull (combine f h) g π m k (pull f h π m k x)) =
      pull f (combine h g) π m k x := by
  obtain ⟨z, rfl⟩ := (multiples f π m k).mkQ_surjective x
  exact congrArg (mk (combine f (combine h g)) π m k)
    (show Reindex.arrays _ (combine_assoc f h g) _
      (integralPull (combine f h) g _ (integralPull f h _ z)) =
      integralPull f (combine h g) _ z from Subtype.ext (restriction_assoc f h g z.property))

theorem pullClasses_assoc (x : H f π m k) :
    Reindex.thickClasses _ (combine_assoc f h g) π m k
      (pullClasses (combine f h) g π m k (pullClasses f h π m k x)) =
      pullClasses f (combine h g) π m k x := by
  obtain ⟨z, rfl⟩ := (boundaries f π m k).mkQ_surjective x
  exact congrArg (cls (combine f (combine h g)) π m k)
    (show Reindex.thickCycles _ (combine_assoc f h g) π m _
      (pullCycles (combine f h) g π m _ (pullCycles f h π m _ z)) =
      pullCycles f (combine h g) π m _ z from Subtype.ext (pull_assoc f h g π z.val))

theorem successive_zero_iff (x : H f π m k) :
    pullClasses (combine f h) g π m k (pullClasses f h π m k x) = 0 ↔
      pullClasses f (combine h g) π m k x = 0 := by
  rw [← pullClasses_assoc]
  constructor
  · intro hz
    rw [hz, map_zero]
  intro hz
  rw [← Reindex.thickClasses_left _ (combine_assoc f h g) π m k
    (pullClasses (combine f h) g π m k (pullClasses f h π m k x)), hz, map_zero]

end Thick
end Successive

variable [Finite α] {ι : Type} [Finite ι] [Nonempty ι] (f : α → R) (h : ι → R)
  {π : R}

theorem vanishes_of_restrict (hh : Admissible h π) (x : H f k)
    (hx : Vanishes (combine f h) π (restrictClasses f h k x)) : Vanishes f π x := by
  obtain ⟨κ, hκ, hne, g, hg, he⟩ := hx
  let := Fintype.ofFinite ι
  exact ⟨ι × κ, inferInstance, inferInstance, combine h g, admissible_product h g hh hg,
    (successive_zero_iff f h g x).mp he⟩

theorem vanishes_restrict_iff (hh : Admissible h π) (x : H f k) :
    Vanishes (combine f h) π (restrictClasses f h k x) ↔ Vanishes f π x := by
  refine ⟨vanishes_of_restrict f h hh x, ?_⟩
  rintro ⟨κ, hκ, hne, g, hg, he⟩
  exact ⟨κ, hκ, hne, g, hg, (successive_zero_iff f h g x).mpr (further_right f h g x he)⟩

end ScottishThirtyNine.Charts
end
