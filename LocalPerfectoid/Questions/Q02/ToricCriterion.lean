module

public import LocalPerfectoid.Questions.Q02.SignedCriterion
public import LocalPerfectoid.Questions.Q02.Endpoints

/-!
# The signed criterion with a genuine rational cover

The hypotheses concern only the three coefficient rings. In particular
there is no assumption about any rational localisation, any graph quotient,
a bound for a splitting, or the existence of roots in the global ring.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry
open TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Perfectoid ScottishBook.Question02.Graph

variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] [IsUltrametricDist K]
  {B C D : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [NormOneClass B] [NormOneClass C] [NormOneClass D] [NormMulClass D]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [NormedAlgebra K B] [NormedAlgebra K C] [NormedAlgebra K D]
  {p : ℕ} [Fact p.Prime] {ι ιB ιC : Type*}

set_option maxHeartbeats 1800000 in
/-- A criterion for a complete uniform nonperfectoid domain admitting
a cover by two perfectoid Laurent charts. The uniformity conclusion
also applies to every other single Laurent cut. -/
theorem toric_criterion (hp3 : 3 ≤ p) (hn : 0 < ‖(p:K)‖) (hs : ‖(p:K)‖ < 1)
    (f : B →ₐ[K] D) (g : C →ₐ[K] D)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (uB : B) (uC : C) (hu : f uB = g uC)
    (E : Endpoints g.toRingHom uC)
    {b : ιB → B} (hBasisB : GaussFamily K b)
    (nb : ∀ j, ‖b j‖ ≤ 1) (rb : ∀ j, ∃ x : B, x^p = b j)
    {c : ιC → C} (hBasisC : GaussFamily K c)
    (nc : ∀ j, ‖c j‖ ≤ 1) (rc : ∀ j, ∃ x : C, x^p = c j)
    {z : ι → D} (hz : GaussFamily K z)
    (nz : ∀ i, ‖z i‖ = 1) (rz : ∀ i, ∃ x : D, x^p = z i)
    (clear : ∀ i, ∃ (n : ℕ) (x : B), f x = z i * f uB ^ n)
    {δ : ℝ} (hρ : ‖(p:K)‖ ≤ δ) (hδ : δ < 1)
    (T : ∀ i, Change p δ f.toRingHom g.toRingHom (z i))
    (i : ι) (t : C) (ht : ‖t‖ ≤ 1) (hte : g (t^p) = (p:D)^2 * z i)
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
      IsDomain A ∧ IsUniform A ∧ ¬ IsPerfectoidTateRing p A ∧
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
  let u : A := ⟨(uB,uC),hu⟩
  have hi : Function.Injective f.toRingHom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact norm_eq_zero.mp (by rw [← hf, show f x = 0 from hx, norm_zero])
  have hB : IsPowMul (norm : B → ℝ) := by
    intro x n _
    rw [← hf, map_pow, norm_pow, hf]
  have hC := E.powMul
  have hg : ∀ x, ‖g x‖ ≤ ‖x‖ := fun x => (le_max_left _ _).trans_eq (E.norm_eq x).symm
  obtain ⟨hpb,hpc,hpd,H,hT,hcomp,hU,hnot,hL⟩ :=
    signed_criterion hp3 hn hs hB hC f g (fun x => (hf x).le) hg
      hBasisB nb rb hBasisC nc rc hz nz rz hρ hδ T i t ht hte P hP hPt hdisc hann
  have : Nontrivial D := ⟨0,1,fun he => zero_ne_one (α := ℝ)
    (by simpa only [norm_zero, norm_one] using congrArg norm he)⟩
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  have hdom : IsDomain A := by
    apply Function.Injective.isDomain (f.toRingHom.comp S.l)
    intro x y h
    exact Subtype.ext (Prod.ext (hi h) (E.inj ((S.comm x).symm.trans (h.trans (S.comm y)))))
  refine ⟨hpb,hpc,hpd,H,hT,hcomp,hdom,hU,hnot,hL,?_⟩
  have hun : IsUnit (f uB) := hu.symm ▸ E.unit.map g
  have hnorm : ‖f uB‖ = 1 := hu.symm ▸ E.inner
  have ds : Shift S.f 1 (S.l u) :=
    discShift (φ := f.toRingHom) (u := uB) hf hun hnorm
      (dense_cleared hz f.toRingHom (map_smul f) uB clear)
  exact H.perfectoid_cover (p := p) (pow_equaliser _ _ hB hC) hB hC
    (fun x _ _ => norm_pow x _) u
    (H.annulus_of_shift hC hg E.inj u E.annulusShift)
    (H.disc_of_shift hB (fun x => (hf x).le) hi u ds)

end ScottishBook.Question02.Carry
end
