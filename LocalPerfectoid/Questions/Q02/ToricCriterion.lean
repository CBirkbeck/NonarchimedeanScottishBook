module

public import LocalPerfectoid.Questions.Q02.SignedCriterion
public import LocalPerfectoid.Questions.Q02.Endpoints
public import LocalPerfectoid.Questions.Q02.StableSquare

/-!
# The signed criterion with a genuine rational cover

The hypotheses concern only the three coefficient rings. In particular
there is no assumption about any rational localisation, any graph quotient,
a bound for a splitting, or the existence of roots in the global ring.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry
open TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Perfectoid ScottishBook.Question02.Graph

/-- A natural number of norm strictly between zero and one has
infinitely many distinct powers, even when tested in a target ring. -/
theorem charZero_of_small_nat {R T : Type*} [CommRing R] [NormedCommRing T]
    [NormMulClass T] [NormOneClass T] (φ : R →+* T) (p : ℕ)
    (hn : 0 < ‖(p : T)‖) (hs : ‖(p : T)‖ < 1) : CharZero R := by
  apply charZero_of_inj_zero
  intro q hq
  by_contra h
  have hq' : (q : T) = 0 := by rw [← map_natCast φ, hq, map_zero]
  let a (n : ℕ) : Fin q := ⟨p ^ n % q, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
  have he (n : ℕ) : ((a n).val : T) = (p : T) ^ n := by
    have e := congrArg (fun x : ℕ ↦ (x : T)) (Nat.mod_add_div (p ^ n) q)
    simpa only [Nat.cast_add, Nat.cast_mul, hq', zero_mul, add_zero, Nat.cast_pow] using e
  apply Infinite.not_finite (α := ℕ)
  apply Finite.of_injective a
  intro n m hnm
  apply (pow_right_strictAnti₀ hn hs).injective
  change ‖(p : T)‖ ^ n = ‖(p : T)‖ ^ m
  rw [← norm_pow, ← norm_pow, ← he, ← he, hnm]

variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] [IsUltrametricDist K]
  {B C D : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [NormOneClass B] [NormOneClass C] [NormOneClass D] [NormMulClass D]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [NormedAlgebra K B] [NormedAlgebra K C] [NormedAlgebra K D]
  {p : ℕ} [Fact p.Prime] {ι ιB ιC : Type*}

/-- A criterion for a complete stably uniform nonperfectoid domain
in mixed characteristic admitting a cover by two perfectoid Laurent
charts. The sheaf conclusion holds for every compatible presentation. -/
theorem toric_criterion (hp3 : 3 ≤ p) (hn : 0 < ‖(p : K)‖) (hs : ‖(p : K)‖ < 1)
    (f : B →ₐ[K] D) (g : C →ₐ[K] D)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (uB : B) (uC : C) (hu : f uB = g uC)
    (E : Endpoints g.toRingHom uC)
    {b : ιB → B} (hBasisB : GaussFamily K b)
    (nb : ∀ j, ‖b j‖ ≤ 1) (rb : ∀ j, ∃ x : B, x ^ p = b j)
    {c : ιC → C} (hBasisC : GaussFamily K c)
    (nc : ∀ j, ‖c j‖ ≤ 1) (rc : ∀ j, ∃ x : C, x ^ p = c j)
    {z : ι → D} (hz : GaussFamily K z)
    (nz : ∀ i, ‖z i‖ = 1) (rz : ∀ i, ∃ x : D, x ^ p = z i)
    (clear : ∀ i, ∃ (n : ℕ) (x : B), f x = z i * f uB ^ n)
    {δ : ℝ} (hρ : ‖(p : K)‖ ≤ δ) (hδ : δ < 1)
    (T : ∀ i, Change p δ f.toRingHom g.toRingHom (z i))
    (i : ι) (t : C) (ht : ‖t‖ ≤ 1) (hte : g (t ^ p) = (p : D) ^ 2 * z i)
    (P : D →ₗ[K] K) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hPt : ‖P (g t)‖ = ‖g t‖) (hdisc : ∀ j, P (f (b j)) = 0)
    (hann : ∀ j, DegreeTest p P.toAddMonoidHom ‖g t‖ (g (c j))) :
    letI := IsTateRing.of_normedAlgebra K B
    letI := IsTateRing.of_normedAlgebra K C
    letI := IsTateRing.of_normedAlgebra K D
    letI := ultra_prod (B := B) (C := C)
    let A := equaliser f.toRingHom g.toRingHom
    IsPerfectoidTateRing p B ∧ IsPerfectoidTateRing p C ∧ IsPerfectoidTateRing p D ∧
    (square f.toRingHom g.toRingHom).Strict ∧
    ∃ (_hT : IsTateRing A) (_hcomp : CompleteSpace A),
      IsDomain A ∧ CharZero A ∧ IsPseudoUniformizer (p : A) ∧
      IsUniform A ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
      IsSheafyForEveryPresentation (powerBoundedSubring A) ∧ ¬ IsPerfectoidTateRing p A ∧
      (∀ (Q : PairOfDefinition A) (v w : A) (h : v = 1 ∨ w = 1), IsUniform (Laurent Q v w h)) ∧
      ∃ (U : Bool → Finset A) (d : Bool → A),
        (∀ j, Ideal.span (U j : Set A) = ⊤) ∧
        (∀ (Q : PairOfDefinition A) (j : Bool),
          ∃ hd : Q.HasDenominatorPower (U j) (d j) (Localization.Away (d j)),
            IsPerfectoidTateRing p (ratLoc Q (U j) (d j) hd)) ∧
        spa (powerBoundedSubring A) =
          ⋃ j, rationalSubset (powerBoundedSubring A) (U j) (d j) := by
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
  have hg : ∀ x, ‖g x‖ ≤ ‖x‖ := fun x ↦ (le_max_left _ _).trans_eq (E.norm_eq x).symm
  obtain ⟨hpb, hpc, hpd, H, hT, hcomp, hU, hnot, hL⟩ :=
    signed_criterion hp3 hn hs hB hC f g (fun x ↦ (hf x).le) hg
      hBasisB nb rb hBasisC nc rc hz nz rz hρ hδ T i t ht hte P hP hPt hdisc hann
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
  have hpseudo : IsPseudoUniformizer (p : A) := by
    have huK := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hn)
    apply IsPseudoUniformizer.of_norm_lt_one
    · apply unit_equaliser
      · simpa only [map_natCast] using huK.map (algebraMap K B)
      · simpa only [map_natCast] using huK.map (algebraMap K C)
    · apply norm_p_equaliser
      · rwa [← map_natCast (algebraMap K B), norm_algebraMap']
      · rwa [← map_natCast (algebraMap K C), norm_algebraMap']
  refine ⟨hpb, hpc, hpd, H, hT, hcomp, hdom, hchar, hpseudo, hU, hpres.stable, hpres.sheafy,
    hpres.sheafy_plus (isRingOfIntegralElements_powerBoundedSubring A), hnot, hL, ?_⟩
  have hun : IsUnit (f uB) := hu.symm ▸ E.unit.map g
  have hnorm : ‖f uB‖ = 1 := hu.symm ▸ E.inner
  have ds : Shift S.f 1 (S.l u) :=
    discShift (φ := f.toRingHom) (u := uB) hf hun hnorm
      (dense_cleared hz f.toRingHom (map_smul f) uB clear)
  exact H.perfectoid_cover (p := p) (pow_equaliser _ _ hB hC) hB hC
    (fun x _ _ ↦ norm_pow x _) u
    (H.annulus_of_shift hC hg E.inj u E.annulusShift)
    (H.disc_of_shift hB (fun x ↦ (hf x).le) hi u ds)

end ScottishBook.Question02.Carry
end
