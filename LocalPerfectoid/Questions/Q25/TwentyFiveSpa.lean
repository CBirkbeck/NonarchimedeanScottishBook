module
public import LocalPerfectoid.Questions.Q25.TwentyFiveCompletion
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DirectLimit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
public import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Inverse limit of the adic spectra

The algebraic colimit is isometric at every stage, so topological nilpotence
and power-boundedness can be detected at that stage. This verifies the
hypotheses of the spectrum theorem for directed unions, including for
valuations of higher rank. Completion does not change the spectrum.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Isometric
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum UniformSpace

variable {A : Type*} [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] (f : A →+* A) (h : ∀ x, ‖f x‖ = ‖x‖)

omit [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
include h in
private theorem step_norm (i j : ℕ) (hij : i ≤ j) (x : A) :
    ‖step f i j hij x‖ = ‖x‖ := by
  unfold step
  generalize j - i = n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ']; exact (h _).trans ih

omit [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] [IsTateRing A] in
include h in
private theorem step_continuous (i j : ℕ) (hij : i ≤ j) :
    Continuous (step f i j hij) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, step_norm f h]

include h in
private theorem step_plus (i j : ℕ) (hij : i ≤ j) :
    ∀ x ∈ powerBoundedSubring A, step f i j hij x ∈ powerBoundedSubring A := by
  intro x hx
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  rw [mem_powerBoundedSubring, ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n),
    step_norm f h, ← ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n)]
  exact mem_powerBoundedSubring.mp hx

/-- Inverse limit with the subspace topology from the product over all levels. -/
def compatible : Set (ℕ → spa (powerBoundedSubring A)) :=
  {w | ∀ i j (hij : i ≤ j), comap (step f i j hij) (w j).val = (w i).val}

theorem spa_limit :
    ∃ e : spa (powerBoundedSubring (Limit f h)) ≃ₜ compatible f,
      ∀ x i, ((e x).val i).val = comap (inclusion f h i) x.val := by
  have hc (i j : ℕ) (hij : i ≤ j) (x : A) :
      level f h j (step f i j hij x) = level f h i x :=
    DirectLimit.Ring.of_f (G := fun _ : ℕ ↦ A) (f := step f) hij x
  have hd (x : Colim f h) : ∃ i a, level f h i a = x := by
    obtain ⟨i, a, rfl⟩ := repr f h x
    exact ⟨i, a, rfl⟩
  have hk (i : ℕ) (a b : A) (he : level f h i a = level f h i b) :
      ∃ j, ∃ hij : i ≤ j, step f i j hij a = step f i j hij b := by
    have hs : Isometry (level f h i) := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_level]
    exact ⟨i, le_rfl, congrArg _ (hs.injective he)⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := Colim f h)
  have hP : ∀ a ∈ P.idealOfDefinition, ∃ i y, IsTopologicallyNilpotent y ∧ level f h i y = a := by
    intro a ha
    have hm := P.isTopologicallyNilpotent_of_mem_idealOfDefinition ha
    obtain ⟨i, y, he⟩ := hd a
    refine ⟨i, y, ?_, he⟩
    rw [isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul (fun x n _ ↦ norm_pow x n),
      ← norm_level f h i, he]
    exact (isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul (fun x n _ ↦ norm_pow x n)).mp hm
  have hp (i : ℕ) (x : A) : level f h i x ∈ powerBoundedSubring (Colim f h) ↔
    x ∈ powerBoundedSubring A := by
    rw [mem_powerBoundedSubring, mem_powerBoundedSubring, integral_iff]
  have hp' (x : Colim f h) (hx : x ∈ powerBoundedSubring (Colim f h)) :
      ∃ i, ∃ a ∈ powerBoundedSubring A, level f h i a = x := by
    obtain ⟨i, a, rfl⟩ := repr f h x
    exact ⟨i, a, (hp i a).mp hx, rfl⟩
  let e := spaDirectLimitHomeomorph (A := fun _ : ℕ ↦ A) (t := step f) (φ := level f h)
    (fun _ ↦ powerBoundedSubring A) (powerBoundedSubring (Colim f h))
    (level_continuous f h) (fun i a ↦ (hp i a).mpr) hc hd (step_continuous f h)
    (step_plus f h) hk P hP hp'
  have hD : {w : ℕ → spa (powerBoundedSubring A) | ∀ i j (hij : i ≤ j),
        spaComap (step f i j hij) (step_continuous f h i j hij) _ _ (step_plus f h i j hij)
          (w j) = w i} = compatible f := by
    ext w
    constructor
    · intro hw i j hij
      exact (spaComap_val _ _ _ _ _ _).symm.trans (congrArg Subtype.val (hw i j hij))
    · intro hw i j hij
      exact Subtype.ext ((spaComap_val _ _ _ _ _ _).trans (hw i j hij))
  have hc' : spa (powerBoundedSubring (Limit f h)) =
      spa (completionPlus (powerBoundedSubring (Colim f h))) := by
    rw [completionPlus_def, topologicalClosure_map_coeRingHom_powerBoundedSubring]
  refine ⟨((Homeomorph.setCongr hc').trans
    (spaCompletionHomeomorph (powerBoundedSubring (Colim f h)))).trans
    (e.trans (Homeomorph.setCongr hD)), ?_⟩
  intro x i
  change ((e (spaCompletionHomeomorph (powerBoundedSubring (Colim f h))
    ((Homeomorph.setCongr hc') x))).val i).val = _
  unfold e
  rw [spaDirectLimitHomeomorph_apply_coe, spaComap_val,
    spaCompletionHomeomorph_apply, spaComap_val, ValuationSpectrum.comap_comap]
  rfl

end ScottishTwentyFive.Isometric
