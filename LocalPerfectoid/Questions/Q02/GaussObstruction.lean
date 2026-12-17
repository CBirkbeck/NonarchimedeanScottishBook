module

public import LocalPerfectoid.Questions.Q02.SignedChange
public import LocalPerfectoid.Questions.Q02.Projection

/-!
# Checking the obstruction on monomials

Choose a unit-normalised Gauss family on each chart. For the disc only
a support check is needed. On the annulus we distinguish the untwisted
monomials from those involving a newest torus variable. For the latter,
the support checks are on powers of the original variable and of the
correction term, before applying the change of coordinates.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry

open IsUltrametricDist TauCeti.Huber TauCeti.Perfectoid

variable {K D F : Type*} [NontriviallyNormedField K] [NormedCommRing D]
  [NormedAddCommGroup F] [IsUltrametricDist F] {p : ℕ}

theorem GaussFamily.bound [NormedSpace K D] [NormedSpace K F] {ι : Type*}
    {z : ι → D} (hz : GaussFamily K z) (L : D →+ F)
    (hL : ∀ a : K, ∀ x, L (a • x) = a • L x) (hc : ∀ x, ‖L x‖ ≤ ‖x‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ‖L (z i)‖ ≤ M) (x : D) : ‖L x‖ ≤ M * ‖x‖ := by
  by_contra! hbad
  have hpos := (mul_nonneg hM (norm_nonneg _)).trans_lt hbad
  obtain ⟨s, a, ha, err⟩ := hz x (‖L x‖ / 2) (half_pos hpos)
  let y := ∑ i ∈ s, a i • z i
  have he : ‖L x - L y‖ < ‖L x‖ := by
    rw [← map_sub]
    exact (hc _).trans_lt (err.trans_lt (half_lt_self hpos))
  have hs : ‖L y‖ ≤ M * ‖x‖ := by
    dsimp only [y]
    rw [map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM (norm_nonneg _)) fun i hi ↦ ?_
    rw [hL, norm_smul, mul_comm M]
    exact mul_le_mul (ha i hi) (h i) (norm_nonneg _) (norm_nonneg _)
  have H := triangle_lt (z := (0 : F)) he (by rw [sub_zero]; exact hs.trans_lt hbad)
  rw [sub_zero] at H
  exact lt_irrefl _ H

/-- A test on a single normalised annulus monomial, after restricting
to the overlap. In the bare case the bound is the ordinary annulus weight.
In the other two cases the equality tests are just degree constraints. -/
inductive DegreeTest (p : ℕ) (P : D →+ F) (r : ℝ) : D → Prop where
  | bare (d : D) (support : P d = 0 ∨ ‖d‖ ≤ r) : DegreeTest p P r d
  | positive (A X x y : D) (m : ℕ)
      (hA : ‖A‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
      (he : ‖X - (x + y)‖ ≤ ‖(p : D)‖) (hm : 0 < m)
      (degree : ∀ j ≤ m, m ≠ p * j → P (A * (y ^ j * x ^ (m - j))) = 0) :
      DegreeTest p P r (A * X ^ m)
  | negative (A X V x u y : D) (m : ℕ)
      (hA : ‖A‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ < 1)
      (hX : X * V = 1) (hx : x * u = 1) (he : ‖X - (x + y)‖ ≤ ‖(p : D)‖)
      (degree : ∀ (k j : ℕ), 0 < k → P (A * u ^ k * y ^ j) = 0) :
      DegreeTest p P r (A * V ^ (m + 1))

variable [NormOneClass D] [IsUltrametricDist D]

theorem DegreeTest.bound {P : D →+ F} (hp : 0 < p) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    {r : ℝ} (hr : ‖(p : D)‖ ≤ r) {d : D} (h : DegreeTest p P r d) : ‖P d‖ ≤ r := by
  cases h with
  | bare d h =>
    rcases h with h | h
    · rw [h, norm_zero]
      exact (norm_nonneg _).trans hr
    · exact (hP _).trans h
  | positive A X x y m hA hX hx hy he hm hd =>
    exact (positive_projection hp P hP hA hX hx hy he hm hd).trans hr
  | negative A X V x u y m hA hV hu hy hX hx he hd =>
    exact (negative_projection p P hP hA hV hu hy
      ((inverse_error hX hx hV hu).trans he) hd m).trans hr

omit [IsUltrametricDist D] in
/-- At the exceptional monomial the projected coefficient has norm
|p|^(2/p). For p > 2 it survives every error of size at most |p|. -/
theorem coefficient_gap [NormMulClass D] (hp : 3 ≤ p) (hu : IsUnit (p : D))
    (hs : ‖(p : D)‖ < 1) {z t : D} (hz : ‖z‖ = 1) (ht : t ^ p = (p : D) ^ 2 * z) :
    ‖(p : D)‖ < ‖t‖ := by
  have hn : 0 < ‖(p : D)‖ := by
    have he := congrArg norm hu.unit.mul_inv
    rw [norm_mul, norm_one, hu.unit_spec] at he
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
      rw [← h, zero_mul] at he
      exact zero_ne_one he
  have he := congrArg norm ht
  rw [norm_pow, norm_mul, norm_pow, hz, mul_one] at he
  apply lt_of_not_ge
  intro h
  have H : ‖(p : D)‖ ^ p < ‖(p : D)‖ ^ 2 := by
    apply (pow_le_pow_of_le_one hn.le hs.le hp).trans_lt
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) hs
  apply H.not_ge
  exact he.ge.trans (pow_le_pow_left₀ (norm_nonneg _) h p)

variable {B C ι ιB ιC : Type*} [NormedCommRing B] [NormedCommRing C]
  [NormOneClass B] [NormOneClass C] [IsUltrametricDist B] [IsUltrametricDist C]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D] [NormMulClass D]
  [NormedSpace K B] [NormedSpace K C] [NormedSpace K D] [NormedSpace K F]
  [SMulCommClass K D D]

/-- A monomial criterion. No estimate on all elements of the annulus,
surjectivity of the difference map, or missing global root is assumed. -/
theorem gauss_obstruction [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : B →+* D} {g : C →+* D} {δ : ℝ}
    (hub : IsUnit (p : B)) (huc : IsUnit (p : C))
    (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    (hρ : ‖(p : D)‖ ≤ δ) (hs : δ < 1)
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ b, ‖f b‖ ≤ ‖b‖) (hg' : ∀ c, ‖g c‖ ≤ ‖c‖)
    (hfK : ∀ (a : K) (x : B), f (a • x) = a • f x)
    (hgK : ∀ (a : K) (x : C), g (a • x) = a • g x)
    {z : ι → D} (hz : GaussFamily K z) (T : ∀ i, Change p δ f g (z i))
    (i : ι) (hi : ‖z i‖ = 1) (t : C) (ht : ‖t‖ ≤ 1) (hte : g (t ^ p) = (p : D) ^ 2 * z i)
    (P : D →+ F) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hPK : ∀ (a : K) (x : D), P (a • x) = a • P x) (hPt : ‖P (g t)‖ = ‖g t‖)
    {b : ιB → B} (hBasisB : GaussFamily K b) (hdisc : ∀ j, P (f (b j)) = 0)
    {c : ιC → C} (hBasisC : GaussFamily K c)
    (hann : ∀ j, DegreeTest p P ‖g t‖ (g (c j))) :
    letI := tate_equaliser f g hub huc hb hc
    letI := complete_equaliser hf hg
    IsUniform (equaliser f g) ∧ ¬ IsPerfectoidTateRing p (equaliser f g) := by
  have hu : IsUnit (p : D) := by simpa only [map_natCast] using hub.map f
  have hgap := coefficient_gap hp3 hu (hρ.trans_lt hs) hi ((map_pow g t p).symm.trans hte)
  refine signed_obstruction hp3 hub huc hb hc hB hC hρ hs hf hg hfK hgK hz T i t ht hte
    P hP ?_ ?_ (by rwa [hPt])
  · intro x
    have H := hBasisB.bound (P.comp f.toAddMonoidHom)
      (fun a y ↦ by change P (f (a • y)) = a • P (f y); rw [hfK, hPK])
      (fun y ↦ (hP _).trans (hf' y)) (le_refl 0)
      (fun j ↦ (norm_le_zero_iff.mpr (hdisc j))) x
    rw [zero_mul] at H
    exact norm_le_zero_iff.mp H
  · intro x
    rw [hPt]
    exact hBasisC.bound (P.comp g.toAddMonoidHom)
      (fun a y ↦ by change P (g (a • y)) = a • P (g y); rw [hgK, hPK])
      (fun y ↦ (hP _).trans (hg' y)) (norm_nonneg _)
      (fun j ↦ (hann j).bound (by omega) hP hgap.le) x

end ScottishBook.Question02.Carry
end
