module

public import LocalPerfectoid.Questions.Q02.MonomialTowers
public import LocalPerfectoid.Questions.Q02.DeepCriterion

/-!
# The annulus criterion for the two-root construction

Fix the actual completed circle with its corrected coordinates. This
file specifies the local annulus data supplied in Sheafy and derives the
full geometric conclusion from them. The disc, the overlap, the roots,
the distinction of variables, and the coefficient functional have all
been chosen before the annulus is considered.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric

open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    [IsAlgClosed K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [IsUltrametricDist F] [CompleteSpace F] (e : GaussMap K M F) {p : ℕ} [Fact p.Prime]

/-- The annulus must realise the specified W towers on the inner boundary.
There are no global ring, quotient, sheaf or perfectoidness assumptions. -/
def Annulus (T : circle p → Twist p (D e p)) : Prop :=
  letI := alg e (circle p)
  ∃ (C : Type) (_ : NormedCommRing C) (_ : NormOneClass C) (_ : IsUltrametricDist C)
    (_ : CompleteSpace C) (_ : NormedAlgebra K C)
    (g : C →ₐ[K] D e p) (u : C) (outer : C → ℝ),
    g u = restrict e p (uB e p) ∧ IsUnit u ∧ Function.Injective g ∧
    (∀ x, 0 ≤ outer x) ∧ (∀ x y, outer (x * y) = outer x * outer y) ∧
    (∀ x, ‖x‖ = max ‖g x‖ (outer x)) ∧ 1 < outer u ∧
    Nonempty (Triangular g.toRingHom T) ∧
    (∀ S : Subring (D e p), g.toRingHom.range ≤ S →
      (∀ i, (T i).InSubring S) → ∀ j, z e p j ∈ S) ∧
    (∀ i, ∃ W : C, ‖W‖ ≤ 1 ∧ g W = (T i).W 2) ∧
    ∃ (a : K) (t : C), (a ^ p) ^ p = (p : K) ^ 2 * scalarRoots K p 1 ∧ ‖t‖ ≤ 1 ∧
      g t = a • z e p (target p) ∧
      ∃ (J : Type) (c : J → C), GaussFamily K c ∧
        (∀ j, ‖c j‖ ≤ 1) ∧ (∀ j, ∃ x : C, x ^ p = c j) ∧
        ∀ j, LastVariable T (read e (circle p) (target p).val).toLinearMap.toAddMonoidHom
          ‖g t‖ (g (c j))

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem radii (hs : ‖(p : K)‖ < 1) :
    Radii p ‖(p : K)‖ ‖scalarRoots K p 1‖ ‖scalarRoots K p 2‖ := by
  have hp := (Fact.out : p.Prime)
  refine ⟨hp, norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero), hs,
    norm_nonneg _, scalarRoots_small hs _, norm_nonneg _, scalarRoots_small hs _, ?_, ?_⟩
  · rw [← norm_pow, show scalarRoots K p 1 ^ p = (p : K) from scalarRoots_step K 0]
  · rw [← norm_pow, show scalarRoots K p 2 ^ p = scalarRoots K p 1 from scalarRoots_step K 1]

theorem of_annulus (hs : ‖(p : K)‖ < 1)
    (T : circle p → Twist p (D e p))
    (hT : ∀ i, (T i).w = torus e p (fresh i.val) ∧ (T i).b = small e i)
    (H : Annulus e T) : SheafyCounterexampleOver p K := by
  let := complete e (disc p)
  let := complete e (circle p)
  let := alg e (disc p)
  let := alg e (circle p)
  obtain ⟨C, _, _, _, _, _, g, u, outer, hu, hunit, hinj, hpos, hmul, hmax, ho, ⟨tri⟩,
    hgen, hW, a, t, ha, ht, hgt, J, c, hc, nc, rc, hann⟩ := H
  choose W hn he using hW
  have hin : ‖g u‖ = 1 := by rw [hu, restrict_norm]; exact monomial_norm e _ _
  let d := (p : K) ^ 2 * scalarRoots K p 1
  let d' := algebraMap K (D e p) d
  have hte : g ((t ^ p) ^ p) = d' * z e p (special p) := by
    rw [map_pow, map_pow, hgt, Algebra.smul_def, mul_pow, mul_pow,
      ← map_pow, ← map_pow, ha, target_power]
  have hpD : ‖(p : D e p)‖ = ‖(p : K)‖ := by
    rw [← map_natCast (algebraMap K (D e p)), norm_algebraMap']
  have R : Radii p ‖(p : D e p)‖ ‖scalarRoots K p 1‖ ‖scalarRoots K p 2‖ :=
    hpD.symm ▸ radii hs
  have hd : ‖d'‖ = ‖(p : D e p)‖ ^ 2 * ‖scalarRoots K p 1‖ := by
    unfold d'
    rw [hpD, norm_algebraMap']
    unfold d
    rw [norm_mul, norm_pow]
  have hdunit : IsUnit d' := by
    apply IsUnit.map (algebraMap K (D e p))
    apply isUnit_iff_ne_zero.mpr
    apply norm_pos_iff.mp
    unfold d
    rw [norm_mul, norm_pow]
    exact mul_pos (pow_pos (radii hs).pos _) ((radii hs).pos.trans_le (radii hs).ra)
  refine deep_criterion hs (restrict e p) g (restrict_norm e p) (uB e p)
    u hu.symm outer hpos hmul hmax ho hin hunit hinj (family e (disc p))
    (fun i ↦ (monomial_norm e _ i).le) (has_roots e (disc p) p (fun _ ↦ root_disc))
    hc nc rc (family e (circle p)) (monomial_norm e _)
    (has_roots e (circle p) p (fun _ ↦ root_circle)) (clear_monomial e p)
    R d' hd hdunit T tri hgen (fun i ↦ discRoot e p (fresh i.val)) W
    (fun i ↦ (discRoot_norm e p _).le) hn ?_ he ?_ ?_ ?_ (special p) t ht hte
    (read e (circle p) (target p).val).toLinearMap (read_le e _ _) ?_
    (disc_projection e p) hann
  · intro j
    rw [(hT j).1]
    exact discRoot_restrict e _
  · intro j
    rw [(hT j).2, hpD]
    exact (small_norm e j 0).le
  · intro j
    rw [(hT j).2]
    exact (small_norm e j 1).le
  · intro j
    rw [(hT j).2, small_one, ← mul_assoc]
    change _ * (algebraMap K (D e p)) ((p : K) * scalarRoots K p 1) * _ = _
    unfold d' d
    rw [map_mul, map_mul, map_pow, map_natCast, sq, mul_assoc (p : D e p) (p : D e p)]
  · rw [hgt]
    exact projection_target e p a

/-- The common field, the torus indexing and all the twisted towers
exist over each field under consideration. Only the annulus input is
quantified universally. -/
theorem reduce_to_annulus (hs : ‖(p : K)‖ < 1)
    (build : ∀ {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
      (f : GaussMap K M L) (T : circle p → Twist p (D f p)),
      (∀ i, (T i).w = torus f p (fresh i.val) ∧ (T i).b = small f i) → Annulus f T) :
    SheafyCounterexampleOver p K := by
  obtain ⟨L, _, _, _, ⟨f⟩⟩ := GaussMap.exists_complete K M
  obtain ⟨T, hT⟩ := concrete_twists f hs
  exact of_annulus f hs T hT (build f T hT)

end ScottishBook.Question02.Toric
end
end
