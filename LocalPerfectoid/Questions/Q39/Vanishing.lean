module

public import LocalPerfectoid.Questions.Q39.Bockstein

/-!
# Bounded cohomology via finite thickenings

The image of positive-degree integral cohomology in a fixed reduction
is the union of the kernels of multiplication by powers of π into higher
thickenings. For a bound in consecutive positive degrees we can use the
same power as the desired bound. All tests above degree one then involve
only the single sheaf modulo π^(N+1).
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Integral

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory CategoryTheory.Limits
  TopologicalSpace Opposite

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (sections P R).IsSheaf) {π : R}

theorem thicken_square {a r b : R} (e : r * a = b) :
    𝟙 _ ≫ mult hR hP hs b = mult hR hP hs a ≫ mult hR hP hs r := by
  rw [Category.id_comp, ← mult_mul, e]

/-- Multiplication by r from reduction modulo a into reduction modulo ra. -/
def thickenBy {a r b : R} (e : r * a = b) :
    modSheaf hR hP hs a ⟶ modSheaf hR hP hs b :=
  cokernel.map _ _ _ _ (thicken_square hR hP hs e)

theorem thickenBy_comm {a r b : R} (e : r * a = b) :
    reduce hR hP hs a ≫ thickenBy hR hP hs e =
      mult hR hP hs r ≫ reduce hR hP hs b :=
  by simp [reduce, thickenBy, cokernel.map]

/-- Multiplication by π^m shifts the exponent from t to t+m. -/
def thicken (π : R) (t m : ℕ) :
    quotientSheaf hR hP hs π t ⟶ quotientSheaf hR hP hs π (t + m) :=
  thickenBy hR hP hs (r := π ^ m) (by rw [mul_comm, pow_add])

theorem thicken_comm (π : R) (t m : ℕ) :
    reduce hR hP hs (π ^ t) ≫ thicken hR hP hs π t m =
      mult hR hP hs (π ^ m) ≫ reduce hR hP hs (π ^ (t + m)) :=
  thickenBy_comm hR hP hs _

/-- Version starting at the modulus π, matching the codomain of lower. -/
def thickenOne (π : R) (m : ℕ) :
    modSheaf hR hP hs π ⟶ quotientSheaf hR hP hs π (m + 1) :=
  thickenBy hR hP hs (pow_succ π m).symm

theorem thickenOne_comm (π : R) (m : ℕ) :
    reduce hR hP hs π ≫ thickenOne hR hP hs π m =
      mult hR hP hs (π ^ m) ≫ reduce hR hP hs (π ^ (m + 1)) :=
  thickenBy_comm hR hP hs _

/-- Multiplication on the actual cokernel sheaf. -/
def modMult (π : R) (t : ℕ) (r : R) :
    quotientSheaf hR hP hs π t ⟶ quotientSheaf hR hP hs π t :=
  cokernel.map _ _ (mult hR hP hs r) (mult hR hP hs r) (by
    rw [← mult_mul, ← mult_mul, mul_comm])

theorem modMult_comm (π : R) (t : ℕ) (r : R) :
    reduce hR hP hs (π ^ t) ≫ modMult hR hP hs π t r =
      mult hR hP hs r ≫ reduce hR hP hs (π ^ t) :=
  by simp [reduce, modMult, cokernel.map]

theorem lower_thickenOne (π : R) (N : ℕ) :
    lower hR hP hs π N ≫ thickenOne hR hP hs π N = modMult hR hP hs π (N + 1) (π ^ N) := by
  apply (cancel_epi (reduce hR hP hs (π ^ (N + 1)))).mp
  rw [← Category.assoc, lower_comm, Category.id_comp, thickenOne_comm, modMult_comm]

/-- The left vertical arrow in the morphism of short exact sequences
is the identity. Hence the boundary is unchanged by thickening. -/
theorem thickenBy_connect {a r b : R} (e : r * a = b) (ha : IsUnit (a : B))
    (hb : IsUnit (b : B)) (q : ℕ) (x : (modSheaf hR hP hs a).H q) :
    (sequence hR hP hs hb).connect q (Sheaf.H.map (thickenBy hR hP hs e) q x) =
      (sequence hR hP hs ha).connect q x := by
  let S := ShortComplex.mk _ _ (cokernel.condition (mult hR hP hs a))
  let T := ShortComplex.mk _ _ (cokernel.condition (mult hR hP hs b))
  let f : S ⟶ T := ShortComplex.homMk (𝟙 _) (mult hR hP hs r) (thickenBy hR hP hs e)
    (thicken_square hR hP hs e) (thickenBy_comm hR hP hs e).symm
  exact (Sheaf.H.δ_naturality q (q + 1) rfl (mult_shortExact hR hP hs ha)
    (mult_shortExact hR hP hs hb) f x).trans (Sheaf.H.map_id_apply _)

theorem lift_of_thickenBy_eq_zero {a r b : R} (e : r * a = b) (ha : IsUnit (a : B))
    (hb : IsUnit (b : B)) (q : ℕ) (x : (modSheaf hR hP hs a).H q)
    (hx : Sheaf.H.map (thickenBy hR hP hs e) q x = 0) :
    ∃ y : H hR hP hs q, Sheaf.H.map (reduce hR hP hs a) q y = x := by
  apply ((sequence hR hP hs ha).exactConnect q x).mp
  rw [← thickenBy_connect hR hP hs e ha hb, hx, map_zero]

theorem thickenBy_reduce {a r b : R} (e : r * a = b) (q : ℕ) (y : H hR hP hs q) :
    Sheaf.H.map (thickenBy hR hP hs e) q (Sheaf.H.map (reduce hR hP hs a) q y) =
      Sheaf.H.map (reduce hR hP hs b) q (r • y) := by
  rw [← Sheaf.H.map_comp_apply, thickenBy_comm, Sheaf.H.map_comp_apply]
  rfl

variable (hπ : IsPseudoUniformizer (π : B))

include hπ in
/-- A positive-degree class modulo π^t comes from an integral class iff
some multiplication into a higher thickening kills it. -/
theorem lift_iff_thicken [IsTateRing B] (t k : ℕ)
    (x : (quotientSheaf hR hP hs π t).H (k + 1)) :
    (∃ y : H hR hP hs (k + 1), Sheaf.H.map (reduce hR hP hs (π ^ t)) (k + 1) y = x) ↔
      ∃ m, Sheaf.H.map (thicken hR hP hs π t m) (k + 1) x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨m, hm⟩ := power_torsion hR hP hs hπ k y
    exact ⟨m, by rw [thicken, thickenBy_reduce, hm, map_zero]⟩
  · rintro ⟨m, hm⟩
    have hu (n : ℕ) : IsUnit (↑(π ^ n) : B) := by rw [Subring.coe_pow]; exact hπ.isUnit.pow _
    exact lift_of_thickenBy_eq_zero hR hP hs (r := π ^ m) (by rw [mul_comm, pow_add])
      (hu t) (hu (t + m)) _ x hm

include hπ in
/-- A test for an individual degree q+1 with q positive. The power
used in the target may depend on the class. -/
theorem bounded_iff_vanish [IsTateRing B] (N q : ℕ) (hq : 0 < q) :
    (∀ z : H hR hP hs (q + 1), π ^ N • z = 0) ↔
      ∀ x : (quotientSheaf hR hP hs π (N + 1)).H q, ∃ m,
        Sheaf.H.map (thickenOne hR hP hs π m) q
          (Sheaf.H.map (lower hR hP hs π N) q x) = 0 := by
  rw [bounded_iff_lift hR hP hs hπ N q]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x
    obtain ⟨m, hm⟩ := power_torsion hR hP hs hπ k y
    exact ⟨m, by rw [← hy, thickenOne, thickenBy_reduce, hm, map_zero]⟩
  · intro h x
    obtain ⟨m, hm⟩ := h x
    exact lift_of_thickenBy_eq_zero hR hP hs (pow_succ π m).symm hπ.isUnit
      (by rw [Subring.coe_pow]; exact hπ.isUnit.pow _) _ _ hm

include hπ in
/-- With the same bound in the preceding degree we can take m=N,
so reduction then thickening is simply multiplication on one quotient.
This step is valid even in degree zero if its hypothesis holds there. -/
theorem step_iff_modMult [IsTateRing B] (N q : ℕ)
    (prev : ∀ y : H hR hP hs q, π ^ N • y = 0) :
    (∀ z : H hR hP hs (q + 1), π ^ N • z = 0) ↔
      ∀ x : (quotientSheaf hR hP hs π (N + 1)).H q,
        Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) q x = 0 := by
  rw [bounded_iff_lift hR hP hs hπ N q, ← lower_thickenOne]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x
    rw [Sheaf.H.map_comp_apply, ← hy, thickenOne, thickenBy_reduce, prev, map_zero]
  · intro h x
    have hx := h x
    rw [Sheaf.H.map_comp_apply] at hx
    exact lift_of_thickenBy_eq_zero hR hP hs (pow_succ π N).symm hπ.isUnit
      (by rw [Subring.coe_pow]; exact hπ.isUnit.pow _) _ _ hx

include hπ in
/-- To bound degrees 1 through j+1, test degree one separately and
test degrees 1 through j modulo the single power π^(N+1). -/
theorem range_iff_modMult [IsTateRing B] (N j : ℕ) :
    (∀ i : Fin (j + 1), ∀ z : H hR hP hs (i.val + 1), π ^ N • z = 0) ↔
      (∀ z : H hR hP hs 1, π ^ N • z = 0) ∧
      ∀ i : Fin j, ∀ x : (quotientSheaf hR hP hs π (N + 1)).H (i.val + 1),
        Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) (i.val + 1) x = 0 := by
  constructor
  · intro h
    refine ⟨h 0, fun i ↦ ?_⟩
    exact (step_iff_modMult hR hP hs hπ N (i.val + 1) (h i.castSucc)).mp (h i.succ)
  · rintro ⟨h₁, h⟩ ⟨i, hi⟩
    change ∀ z : H hR hP hs (i + 1), π ^ N • z = 0
    induction i with
    | zero => exact h₁
    | succ i ih =>
      exact (step_iff_modMult hR hP hs hπ N (i + 1) (ih (Nat.lt_of_succ_lt hi))).mpr
        (h ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

include hπ in
/-- A bounded-range criterion with no positive-degree integral
lifting condition. Degree one uses denominator-one chart equations. -/
theorem range_iff_vanish [IsTateRing B] (N j : ℕ) :
    (∀ i : Fin (j + 1), ∀ z : H hR hP hs (i.val + 1), π ^ N • z = 0) ↔
      (∀ x : (quotientSheaf hR hP hs π (N + 1)).H 0,
        ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → R) (hg : Admissible g π)
          (y : cycles g 1 1),
          Sheaf.H.map (reduce hR hP hs π) 0
            (toZero hR hP hs hπ g hg (realize g 1 1 y)) =
              Sheaf.H.map (lower hR hP hs π N) 0 x) ∧
      ∀ i : Fin j, ∀ x : (quotientSheaf hR hP hs π (N + 1)).H (i.val + 1),
        Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) (i.val + 1) x = 0 := by
  rw [range_iff_modMult hR hP hs hπ N j, first_iff hR hP hs hπ N]

include hπ in
/-- A test at just one modulus, valid even in degree one. -/
theorem bounded_iff_modMult_lift [IsTateRing B] (N q : ℕ) :
    (∀ z : H hR hP hs (q + 1), π ^ N • z = 0) ↔
      ∀ x : (quotientSheaf hR hP hs π (N + 1)).H q, ∃ y : H hR hP hs q,
        Sheaf.H.map (reduce hR hP hs (π ^ (N + 1))) q y =
          Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) q x := by
  have hu : IsUnit (↑(π ^ (N + 1)) : B) := by rw [Subring.coe_pow]; exact hπ.isUnit.pow _
  rw [bounded_iff_lift hR hP hs hπ N q, ← lower_thickenOne]
  apply forall_congr'
  intro x
  rw [Sheaf.H.map_comp_apply]
  refine ((sequence hR hP hs hπ.isUnit).exactConnect q _).symm.trans ?_
  refine Iff.trans ?_ ((sequence hR hP hs hu).exactConnect q _)
  exact iff_of_eq (congrArg (· = 0) (thickenBy_connect hR hP hs (pow_succ π N).symm
    hπ.isUnit hu q (Sheaf.H.map (lower hR hP hs π N) q x)).symm)

/-- Degree-zero images in the single thickening lift from explicit
denominator-one chart functions. -/
theorem first_iff_modMult [IsTateRing B] (N : ℕ) :
    (∀ z : H hR hP hs 1, π ^ N • z = 0) ↔
      ∀ x : (quotientSheaf hR hP hs π (N + 1)).H 0,
        ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → R) (hg : Admissible g π)
          (y : cycles g 1 1),
          Sheaf.H.map (reduce hR hP hs (π ^ (N + 1))) 0
            (toZero hR hP hs hπ g hg (realize g 1 1 y)) =
              Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) 0 x := by
  rw [bounded_iff_modMult_lift hR hP hs hπ N 0]
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := h x
    obtain ⟨ι, hi, hn, g, hg, y, rfl⟩ := toZero_surjective hR hP hs hπ z
    exact ⟨ι, hi, hn, g, hg, y, hz⟩
  · intro h x
    obtain ⟨ι, hi, hn, g, hg, y, he⟩ := h x
    exact ⟨_, he⟩

/-- The same endomorphism on the same quotient sheaf in every degree.
Its image in degree zero must lift from chart functions. In higher
degrees through j its image must vanish. -/
theorem range_iff_single [IsTateRing B] (N j : ℕ) :
    (∀ i : Fin (j + 1), ∀ z : H hR hP hs (i.val + 1), π ^ N • z = 0) ↔
      (∀ x : (quotientSheaf hR hP hs π (N + 1)).H 0,
        ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → R) (hg : Admissible g π)
          (y : cycles g 1 1),
          Sheaf.H.map (reduce hR hP hs (π ^ (N + 1))) 0
            (toZero hR hP hs hπ g hg (realize g 1 1 y)) =
              Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) 0 x) ∧
      ∀ i : Fin j, ∀ x : (quotientSheaf hR hP hs π (N + 1)).H (i.val + 1),
        Sheaf.H.map (modMult hR hP hs π (N + 1) (π ^ N)) (i.val + 1) x = 0 := by
  rw [range_iff_modMult hR hP hs hπ N j, first_iff_modMult hR hP hs hπ N]

/-- On each stalk the cokernel endomorphism is multiplication by the
image of the scalar in the local ring quotient. -/
theorem modMult_stalk (x : spa R) (t : ℕ) (r : R)
    (z : (stalkAt x).obj (quotientSheaf hR hP hs π t)) :
    (quotientStalkIso hR hP hs x hπ t).hom ((stalkAt x).map (modMult hR hP hs π t r) z) =
      Ideal.Quotient.mk (Ideal.span {Center.plusBase hR hP x hπ π ^ t})
        (Center.plusBase hR hP x hπ r) * (quotientStalkIso hR hP hs x hπ t).hom z := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((quotientStalkIso hR hP hs x hπ t).hom z)
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (additiveStalk hR hP hs x).hom).2 w
  have : (stalkAt x).map (reduce hR hP hs (π ^ t)) a = z :=
    (ConcreteCategory.bijective_of_isIso (quotientStalkIso hR hP hs x hπ t).hom).1
      ((quotientStalkIso_apply hR hP hs x hπ t a).trans hw)
  subst z
  have e := congrArg ((stalkAt x).map) (modMult_comm hR hP hs π t r)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at e
  have he := ConcreteCategory.congr_hom e a
  simp only [ConcreteCategory.comp_apply] at he
  rw [he]
  unfold reduce
  rw [quotientStalkIso_apply, quotientStalkIso_apply, additiveStalk_mult hR hP hs x hπ, map_mul]

theorem modMult_germ (x : spa R) (t : ℕ) (r : R) (U : Opens ↥(spa R))
    (hx : x ∈ U) (s : (quotientSheaf hR hP hs π t).obj.obj (op U)) :
    (quotientStalkIso hR hP hs x hπ t).hom
      (TopCat.Presheaf.germ (X := TopCat.of ↥(spa R)) (quotientSheaf hR hP hs π t).obj U x hx
        ((modMult hR hP hs π t r).hom.app (op U) s)) =
      Ideal.Quotient.mk (Ideal.span {Center.plusBase hR hP x hπ π ^ t})
        (Center.plusBase hR hP x hπ r) * (quotientStalkIso hR hP hs x hπ t).hom
          (TopCat.Presheaf.germ (X := TopCat.of ↥(spa R)) (quotientSheaf hR hP hs π t).obj U
            x hx s) := by
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of ↥(spa R))
    (C := AddCommGrpCat) U x hx (modMult hR hP hs π t r).hom s
  exact (congrArg (quotientStalkIso hR hP hs x hπ t).hom e.symm).trans
    (modMult_stalk hR hP hs hπ x t r _)

end ScottishThirtyNine.Charts.Integral
end
