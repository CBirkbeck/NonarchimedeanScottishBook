module

public import LocalPerfectoid.Questions.Q02.ToricCriterion
public import LocalPerfectoid.Questions.Q02.TwistDegrees
public import LocalPerfectoid.Questions.Q02.Geometric

/-!
# From triangular chart data to the geometric counterexample statement

The assumptions on the torus variables are now a finite-stage support
condition, corrected root towers, and the grading by the latest original
variable. In particular density of the annulus restriction is a conclusion
of the calculation and the argument needs no tilting theorem.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry
open TauCeti.Huber TauCeti.Perfectoid ScottishBook.Question02.Graph

/-- An annulus monomial either involves no changed variable or has a
latest one. A nonzero power is written with a positive natural numerator
and a separate sign. The weight is measured at the chosen root level. -/
inductive LastVariable {D F ι : Type*} [NormedCommRing D] [NormedAddCommGroup F]
    {p : ℕ} (T : ι → Twist p D) (P : D →+ F) (r : ℝ) : D → Prop where
  | base (d : D) (h : P d = 0 ∨ ‖d‖ ≤ r) : LastVariable T P r d
  | torus (i : ι) (n m : ℕ) (G : Weight P) (A d : D)
      (ha : G.hom 0 A) (hA : ‖A‖ ≤ 1)
      (hw : G.hom 1 ((T i).w n : D)) (hu : G.hom (-1) (↑((T i).w n)⁻¹ : D))
      (hb : G.hom 0 ((T i).b n))
      (hd : d = A * ((T i).W n : D) ^ (m + 1) ∨
        d = A * (↑((T i).W n)⁻¹ : D) ^ (m + 1)) : LastVariable T P r d

theorem LastVariable.test {D F ι : Type*} [NormedCommRing D] [NormedAddCommGroup F]
    [NormOneClass D] [NormMulClass D] {p : ℕ} {T : ι → Twist p D}
    {P : D →+ F} {r : ℝ} {d : D} (hd : LastVariable T P r d) (hp : 0 < p) :
    DegreeTest p P r d := by
  cases hd with
  | base d h => exact .bare d h
  | torus i n m G A d ha hA hw hu hb h =>
    rcases h with rfl | rfl
    · exact (T i).positive hp n _ (Nat.succ_pos m) G hw hu hb ha hA
    · exact (T i).negative hp n _ G hu hb ha hA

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
theorem triangular_criterion (hp3 : 3 ≤ p) (hs : ‖(p : K)‖ < 1)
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
    {δ : ℝ} (hρ : ‖(p : K)‖ ≤ δ) (hδ : δ < 1)
    (T : ι → Twist p D) (tri : Triangular g.toRingHom T)
    (hgen : ∀ S : Subring D, g.toRingHom.range ≤ S →
      (∀ i, (T i).InSubring S) → ∀ j, z j ∈ S)
    (w : ι → B) (W : ι → C)
    (hw : ∀ j, ‖w j‖ ≤ 1) (hW : ∀ j, ‖W j‖ ≤ 1)
    (he : ∀ j, f (w j) = (T j).w 1) (he' : ∀ j, g (W j) = (T j).W 1)
    (hb : ∀ j, (T j).b 1 = (p : D) * z j) (hb₂ : ∀ j, ‖(T j).b 2‖ ≤ δ)
    (i : ι) (t : C) (ht : ‖t‖ ≤ 1) (hte : g (t ^ p) = (p : D) ^ 2 * z i)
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
  let changeData (j : ι) : Change p δ f.toRingHom g.toRingHom (z j) :=
    (T j).change (w j) (W j) (hw j) (hW j) (he j) (he' j) (hb j) (nz j) (hb₂ j)
  let := ultra_prod (B := B) (C := C)
  let A := equaliser f.toRingHom g.toRingHom
  obtain ⟨-, -, -, -, hT, hcomp, hdom, hch, hpseudo, hun, hstable, -, -, hnot, -, U, d, hU, hperf,
    hcov⟩ :=
    toric_criterion hp3 hn hs f g hf uB uC hu E hBasisB nb rb hBasisC nc rc hz nz rz clear
      hρ hδ changeData i t ht hte P hP hPt hdisc (fun j ↦ (hann j).test hp.pos)
  let σ : K →+* A := ((algebraMap K B).prod (algebraMap K C)).codRestrict A
    (fun a ↦ mem_equaliser.mpr ((f.commutes a).trans (g.commutes a).symm))
  have hiso : Isometry σ := by
    apply AddMonoidHomClass.isometry_of_norm
    intro a
    change max ‖algebraMap K B a‖ ‖algebraMap K C a‖ = ‖a‖
    rw [norm_algebraMap', norm_algebraMap', max_self]
  exact geometric_of_cover σ hiso hs hpseudo hun hstable hnot U d hU hperf hcov

end ScottishBook.Question02.Carry
end
