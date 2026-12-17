module

public import LocalPerfectoid.Questions.Q02.DeepObstruction
public import LocalPerfectoid.Questions.Q02.TriangularCriterion

/-!
# The two-root criterion over the coefficient field
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry

open TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Perfectoid ScottishBook.Question02.Graph

section Scalars

variable {K B C D : Type} [NontriviallyNormedField K] [NormedCommRing B] [NormedCommRing C]
  [NormedCommRing D] [NormOneClass B] [NormOneClass C] [NormedAlgebra K B] [NormedAlgebra K C]
  [NormedAlgebra K D]

/-- The scalars in the fibre product of two algebras. -/
def scalarEqualiser (f : B →ₐ[K] D) (g : C →ₐ[K] D) : K →+* equaliser f.toRingHom g.toRingHom :=
  ((algebraMap K B).prod (algebraMap K C)).codRestrict _
    (fun a ↦ mem_equaliser.mpr ((f.commutes a).trans (g.commutes a).symm))

theorem isometry_scalarEqualiser (f : B →ₐ[K] D) (g : C →ₐ[K] D) :
    Isometry (scalarEqualiser f g) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  change max ‖algebraMap K B a‖ ‖algebraMap K C a‖ = ‖a‖
  rw [norm_algebraMap', norm_algebraMap', max_self]

theorem isPseudoUniformizer_equaliser {p : ℕ} (f : B →ₐ[K] D) (g : C →ₐ[K] D)
    (hn : 0 < ‖(p : K)‖) (hs : ‖(p : K)‖ < 1) :
    IsPseudoUniformizer (p : equaliser f.toRingHom g.toRingHom) := by
  have hu := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hn)
  apply IsPseudoUniformizer.of_norm_lt_one
  · apply unit_equaliser
    · simpa only [map_natCast] using hu.map (algebraMap K B)
    · simpa only [map_natCast] using hu.map (algebraMap K C)
  · apply norm_p_equaliser
    · rwa [← map_natCast (algebraMap K B), norm_algebraMap']
    · rwa [← map_natCast (algebraMap K C), norm_algebraMap']

end Scalars

variable {K : Type} [NontriviallyNormedField K] [IsAlgClosed K] [CharZero K] [IsUltrametricDist K]
  {B C D : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [NormOneClass B] [NormOneClass C] [NormOneClass D] [NormMulClass D]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [NormedAlgebra K B] [NormedAlgebra K C] [NormedAlgebra K D]
  {p : ℕ} [Fact p.Prime] {ι ιB ιC : Type*}

/-- A criterion for a complete stably uniform nonperfectoid domain
in mixed characteristic admitting a cover by two perfectoid Laurent
charts. The sheaf conclusion holds for every compatible presentation. -/
theorem deep_criterion (hs : ‖(p : K)‖ < 1)
    (f : B →ₐ[K] D) (g : C →ₐ[K] D)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (uB : B) (uC : C) (hu : f uB = g uC)
    (outer : C → ℝ) (hpos : ∀ x, 0 ≤ outer x)
    (hmul : ∀ x y, outer (x * y) = outer x * outer y)
    (hmax : ∀ x, ‖x‖ = max ‖g x‖ (outer x))
    (ho : 1 < outer uC) (hin : ‖g uC‖ = 1) (hunit : IsUnit uC)
    (hinj : Function.Injective g)
    {b : ιB → B} (hBasisB : GaussFamily K b)
    (nb : ∀ j, ‖b j‖ ≤ 1) (rb : ∀ j, ∃ x : B, x ^ p = b j)
    {c : ιC → C} (hBasisC : GaussFamily K c)
    (nc : ∀ j, ‖c j‖ ≤ 1) (rc : ∀ j, ∃ x : C, x ^ p = c j)
    {z : ι → D} (hz : GaussFamily K z)
    (nz : ∀ i, ‖z i‖ = 1) (rz : ∀ i, ∃ x : D, x ^ p = z i)
    (clear : ∀ i, ∃ (n : ℕ) (x : B), f x = z i * f uB ^ n)
    {α δ : ℝ} (R : Radii p ‖(p : D)‖ α δ)
    (d : D) (hd : ‖d‖ = ‖(p : D)‖ ^ 2 * α) (hdunit : IsUnit d)
    (T : ι → Twist p D) (tri : Triangular g.toRingHom T)
    (hgen : ∀ S : Subring D, g.toRingHom.range ≤ S →
      (∀ i, (T i).InSubring S) → ∀ j, z j ∈ S)
    (w : ι → B) (W : ι → C)
    (hw : ∀ j, ‖w j‖ ≤ 1) (hW : ∀ j, ‖W j‖ ≤ 1)
    (he : ∀ j, f (w j) = (T j).w 2) (he' : ∀ j, g (W j) = (T j).W 2)
    (h₁ : ∀ j, ‖(T j).b 1‖ ≤ ‖(p : D)‖ * α) (h₂ : ∀ j, ‖(T j).b 2‖ ≤ α * δ)
    (hscale : ∀ j, (p : D) * (T j).b 1 = d * z j)
    (i : ι) (t : C) (ht : ‖t‖ ≤ 1) (hte : g ((t ^ p) ^ p) = d * z i)
    (P : D →ₗ[K] K) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hPt : ‖P (g t)‖ = ‖g t‖) (hdisc : ∀ j, P (f (b j)) = 0)
    (hann : ∀ j, LastVariable T P.toAddMonoidHom ‖g t‖ (g (c j))) :
    SheafyCounterexampleOver p K := by
  have hp := (Fact.out : p.Prime)
  have hn : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpn : 0 < ‖(p : D)‖ := by rwa [← map_natCast (algebraMap K D), norm_algebraMap']
  have hps : ‖(p : D)‖ < 1 := by rwa [← map_natCast (algebraMap K D), norm_algebraMap']
  have hg := tri.dense hp hpn hps
    (fun a : K ↦ ⟨algebraMap K C a, g.commutes a⟩) hz hgen
  let E : Endpoints g.toRingHom uC :=
    ⟨outer, hpos, hmul, hmax, ho, hin, hunit, hinj, hg⟩
  let := IsTateRing.of_normedAlgebra K B
  let := IsTateRing.of_normedAlgebra K C
  let := IsTateRing.of_normedAlgebra K D
  let := ultra_prod (B := B) (C := C)
  let A := equaliser f.toRingHom g.toRingHom
  let S := square f.toRingHom g.toRingHom
  let u : A := ⟨(uB, uC), hu⟩
  have hi : Function.Injective f.toRingHom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact norm_eq_zero.mp (by rw [← hf, show f x = 0 from hx, norm_zero])
  have hB : IsPowMul (norm : B → ℝ) := by
    intro x n _
    rw [← hf, map_pow, norm_pow, hf]
  have hC := E.powMul
  have hg' : ∀ x, ‖g x‖ ≤ ‖x‖ := fun x ↦ (le_max_left _ _).trans_eq (E.norm_eq x).symm
  have hb : ‖(p : B)‖ < 1 := by
    rwa [← map_natCast (algebraMap K B), norm_algebraMap']
  have hc : ‖(p : C)‖ < 1 := by
    rwa [← map_natCast (algebraMap K C), norm_algebraMap']
  have hu₀ := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hn)
  have hub : IsUnit (p : B) := by simpa only [map_natCast] using hu₀.map (algebraMap K B)
  have huc : IsUnit (p : C) := by simpa only [map_natCast] using hu₀.map (algebraMap K C)
  have hD : IsPowMul (norm : D → ℝ) := fun x _ _ ↦ norm_pow x _
  have hfc : Continuous f.toRingHom :=
    (f.toLinearMap.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact (hf x).le)).continuous
  have hgc : Continuous g.toRingHom :=
    (g.toLinearMap.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact hg' x)).continuous
  have hpb := hBasisB.perfectoid hB hn hs nb rb
  have hpc := hBasisC.perfectoid hC hn hs nc rc
  have hpd := hz.perfectoid hD hn hs (fun j ↦ (nz j).le) rz
  let := tate_equaliser f.toRingHom g.toRingHom hub huc hb hc
  let := complete_equaliser hfc hgc
  have lift := deep_split R hfc hgc (map_smul f) (map_smul g) hz d hdunit hd T h₁ h₂ hscale
    (fun j ↦ ((w j) ^ p) ^ p) (fun j ↦ ((W j) ^ p) ^ p)
    (fun j ↦ by
      rw [hB _ hp.pos, hB _ hp.pos]
      exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hw j)))
    (fun j ↦ by
      rw [hC _ hp.pos, hC _ hp.pos]
      exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hW j)))
    (fun j ↦ by
      change f _ = _
      rw [map_pow, map_pow, he, twice_pow (T j).wp])
    (fun j ↦ by
      change g _ = _
      rw [map_pow, map_pow, he', twice_pow (T j).Wp])
  have H := strict_square hfc hgc lift
  have hnot := deep_obstruction R f g hub huc hb hc hB hC (fun x ↦ (hf x).le) hg' d hd lift
    (T i) (h₁ i) (h₂ i) (z i) (nz i) (hscale i) (w i) (W i) t (hw i) (hW i)
    (he i) (he' i) ht hte P hP hPt hBasisB hdisc hBasisC (fun j ↦ (hann j).test hp.pos)
  have : Nontrivial D := ⟨0, 1, fun he ↦ zero_ne_one (α := ℝ)
    (by simpa only [norm_zero, norm_one] using congrArg norm he)⟩
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  have hdom : IsDomain A := by
    apply Function.Injective.isDomain (f.toRingHom.comp S.l)
    intro x y h
    exact Subtype.ext (Prod.ext (hi h) (E.inj ((S.comm x).symm.trans (h.trans (S.comm y)))))
  have hpres : Presented p A := ⟨S, H.exact, H.cl, H.cr, H.cf, H.cg⟩
  have hchar : CharZero A := charZero_of_small_nat (f.toRingHom.comp S.l) p
    (by rwa [← map_natCast (algebraMap K D), norm_algebraMap'])
    (by rwa [← map_natCast (algebraMap K D), norm_algebraMap'])
  have hun : IsUnit (f uB) := hu.symm ▸ E.unit.map g
  have hnorm : ‖f uB‖ = 1 := hu.symm ▸ E.inner
  have ds : Shift S.f 1 (S.l u) :=
    discShift (φ := f.toRingHom) (u := uB) hf hun hnorm
      (dense_cleared hz f.toRingHom (map_smul f) uB clear)
  obtain ⟨U, den, hU, hperf, hcov⟩ :=
    H.perfectoid_cover (p := p) (pow_equaliser _ _ hB hC) hB hC
      (fun x _ _ ↦ norm_pow x _) u
      (H.annulus_of_shift hC hg' E.inj u E.annulusShift)
      (H.disc_of_shift hB (fun x ↦ (hf x).le) hi u ds)
  exact geometric_of_cover (scalarEqualiser f g) (isometry_scalarEqualiser f g) hs
    (isPseudoUniformizer_equaliser f g hn hs) (uniform_equaliser _ _ hub huc hb hc hB hC)
    hpres.stable hnot U den hU hperf hcov

end ScottishBook.Question02.Carry
end
end
