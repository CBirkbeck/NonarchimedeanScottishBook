module

public import LocalPerfectoid.Questions.Q02.ChartPair
public import LocalPerfectoid.Questions.Q02.GaussPerfectoid

/-!
# Question 2: a criterion for the signed two-chart construction

The theorem is conditional on the monomial and restriction data. It does
not assume perfectoidness, a splitting, an integral Frobenius obstruction,
or uniformity of any completed localisation. The Laurent conclusion ranges
over *single* cuts, so it is weaker than stable uniformity. The identification
of specific localisations with the two input charts is a separate problem.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry
open TauCeti.Huber TauCeti.Perfectoid ScottishBook.Question02.Graph

variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] [IsUltrametricDist K]
  {B C D : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
  [NormOneClass B] [NormOneClass C] [NormOneClass D] [NormMulClass D]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [NormedAlgebra K B] [NormedAlgebra K C] [NormedAlgebra K D]
  {p : ℕ} [Fact p.Prime] {ι ιB ιC : Type*}

set_option maxHeartbeats 1000000 in
/-- The common hypotheses for the signed example at any odd prime.
The subscripts 1 on the coordinates in the note denote first roots. -/
theorem signed_criterion (hp3 : 3 ≤ p) (hn : 0 < ‖(p:K)‖) (hs : ‖(p:K)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    (f : B →ₐ[K] D) (g : C →ₐ[K] D)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (hg : ∀ x, ‖g x‖ ≤ ‖x‖)
    {b : ιB → B} (hBasisB : GaussFamily K b)
    (nb : ∀ j, ‖b j‖ ≤ 1) (rb : ∀ j, ∃ x : B, x^p = b j)
    {c : ιC → C} (hBasisC : GaussFamily K c)
    (nc : ∀ j, ‖c j‖ ≤ 1) (rc : ∀ j, ∃ x : C, x^p = c j)
    {z : ι → D} (hz : GaussFamily K z)
    (nz : ∀ i, ‖z i‖ = 1) (rz : ∀ i, ∃ x : D, x^p = z i)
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
      IsUniform A ∧ ¬ IsPerfectoidTateRing p A ∧
      ∀ (Q : PairOfDefinition A) (v w : A) (h : v = 1 ∨ w = 1), IsUniform (Laurent Q v w h) := by
  let := IsTateRing.of_normedAlgebra K B
  let := IsTateRing.of_normedAlgebra K C
  let := IsTateRing.of_normedAlgebra K D
  let := ultra_prod (B := B) (C := C)
  have hb : ‖(p:B)‖ < 1 := by
    rwa [← map_natCast (algebraMap K B), norm_algebraMap']
  have hc : ‖(p:C)‖ < 1 := by
    rwa [← map_natCast (algebraMap K C), norm_algebraMap']
  have hd : ‖(p:D)‖ ≤ δ := by
    rwa [← map_natCast (algebraMap K D), norm_algebraMap']
  have hu := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hn)
  have hub : IsUnit (p:B) := by simpa only [map_natCast] using hu.map (algebraMap K B)
  have huc : IsUnit (p:C) := by simpa only [map_natCast] using hu.map (algebraMap K C)
  have hud : IsUnit (p:D) := by simpa only [map_natCast] using hu.map (algebraMap K D)
  have hD : IsPowMul (norm : D → ℝ) := fun x _ _ => norm_pow x _
  have hfc : Continuous f.toRingHom :=
    (f.toLinearMap.mkContinuous 1 (fun x => by rw [one_mul]; exact hf x)).continuous
  have hgc : Continuous g.toRingHom :=
    (g.toLinearMap.mkContinuous 1 (fun x => by rw [one_mul]; exact hg x)).continuous
  have hpb := hBasisB.perfectoid hB hn hs nb rb
  have hpc := hBasisC.perfectoid hC hn hs nc rc
  have hpd := hz.perfectoid hD hn hs (fun j => (nz j).le) rz
  let := tate_equaliser f.toRingHom g.toRingHom hub huc hb hc
  let := complete_equaliser hfc hgc
  have H := gauss_obstruction hp3 hub huc hb hc hB hC hd hδ hfc hgc hf hg
    (map_smul f) (map_smul g) hz T i (nz i) t ht hte P.toAddMonoidHom hP
    (map_smul P) hPt hBasisB hdisc hBasisC hann
  exact ⟨hpb,hpc,hpd,strict_square hfc hgc
    (split Fact.out hp3 hud hd hδ hfc hgc (map_smul f) (map_smul g) hz T),
    inferInstance,inferInstance,H.1,H.2,
    signed_laurent hp3 hub huc hb hc hB hC hd hδ hfc hgc (map_smul f) (map_smul g) hz T⟩

end ScottishBook.Question02.Carry
end
