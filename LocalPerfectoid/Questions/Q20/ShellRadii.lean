module
public import LocalPerfectoid.Questions.Q20.TargetCuts
public import LocalPerfectoid.Questions.Q20.ShellWeights

/-! # Constructing all correction weights from the base parameter -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

open Filter Solvable glued

variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]
variable {W : Type} [NormedCommRing W]
    {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    (l : ∀ i, H i →+* J i) (r : ∀ i, H (i + 1) →+* J i)
variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    [Algebra A B] [Algebra Z W]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    [∀ i, Algebra (E i) (H i)]
    (a : ∀ i, A →+* E i) (z : A →+* Z)
    {G : Type} [Group G] [∀ i, MulSemiringAction G (J i)] [MulSemiringAction G W]
    [∀ i, MulSemiringAction G (H i)]
variable {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i} {M : ℝ}
    [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]
    [∀ i, Algebra.IsInvariant (E i) (H i) G] [Algebra.IsInvariant Z W G]
variable (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (hz : Surjective z) (hbase : DetectsNorm a z)
    (hE : ∀ i x, ‖algebraMap (E i) (H i) x‖ = ‖x‖)
    (hZ : ∀ x, ‖algebraMap Z W x‖ = ‖x‖)
    (s : ∀ i, F i →+* J i) (hs : ∀ i, Injective (s i))
    (hl : ∀ i x, l i (algebraMap (E i) (H i) x) = s i (L i x))
    (hr : ∀ i x, r i (algebraMap (E (i + 1)) (H (i + 1)) x) = s i (R i x))
    [∀ i, SMulCommClass G (E i) (H i)] [SMulCommClass G Z W]
    (he : ∀ (g : G) i (x : H i), ‖g • x‖ ≤ ‖x‖)
    (hw : ∀ (g : G) (x : W), ‖g • x‖ ≤ ‖x‖)
    (hlg : ∀ (g : G) i x, l i (g • x) = g • l i x)
    (hrg : ∀ (g : G) i x, r i (g • x) = g • r i x)

include D hm hz hbase hE hZ hs hl hr he hw hlg hrg

variable [IsTateRing A] [IsPerfectoidTateRing p A] [Algebra.IsIntegral A B]
    [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B))
    [∀ i, IsUltrametricDist (H i)] [∀ i, CompleteSpace (H i)] [∀ i, IsTateRing (H i)]
    [∀ i, IsPerfectoidTateRing p (H i)] [∀ i, IsUltrametricDist (J i)]
    [∀ i, CompleteSpace (J i)] [∀ i, IsTateRing (J i)] [∀ i, IsPerfectoidTateRing p (J i)]
    [IsUltrametricDist W] [CompleteSpace W] [IsTateRing W] [IsPerfectoidTateRing p W]
    {c : ℝ} (w : ∀ i, Scale (H i) c) (u : ∀ i, Scale (J i) c) (v : Scale W c)
    (hc : 0 < c) (hc' : c < 1)
    (hn : ∀ i, IsPowMul (‖·‖ : H i → ℝ)) (hj : ∀ i, IsPowMul (‖·‖ : J i → ℝ))
    (hW : IsPowMul (‖·‖ : W → ℝ))
    (hl' : ∀ i x, ‖l i x‖ ≤ ‖x‖) (hr' : ∀ i x, ‖r i x‖ ≤ ‖x‖)
    (f : ∀ i, B →+* H i) (b : B →+* W)
    (ha : ∀ i x, f i (algebraMap A B x) = algebraMap (E i) (H i) (a i x))
    (hb : ∀ x, b (algebraMap A B x) = algebraMap Z W (z x))
    (hfg : ∀ i (g : G) x, f i (g • x) = g • f i x)
    (hbg : ∀ (g : G) x, b (g • x) = g • b x)
    (hmatch : ∀ i y, l i (f i y) = r i (f (i + 1) y))
    (π : B) (hfπ : ∀ i, f i π = ((w i).u : H i)) (hbπ : b π = (v.u : W))

include w u v hc hc' hn hj hW hl' hr' ha hb hfg hbg hmatch hfπ hbπ hi

/-- One splitting estimate of size c⁻³, and the norm conditions on d and
p at the specified rational cuts, suffice for the global lifting theorem. -/
theorem of_radii (d : powerBoundedSubring A)
    (hd : Tendsto (fun i ↦ ‖a i d‖) atTop (𝓝 0)) (hboundary : BoundaryExtends p (d : A) b)
    (hA : ∀ x : powerBoundedSubring A, ‖(x : A)‖ ≤ 1)
    (hpA : ‖(p : A)‖ ≤ c ^ (8 * p))
    (e : ℕ → ℕ) (hne : ∀ i, 6 * p ^ (e i) ≤ p ^ (e (i + 1)))
    (hd₁ : ∀ i, ‖L i (a i d)‖ ≤ c ^ (p ^ (e i)))
    (hd₂ : ∀ i, ∃ y : F i, L i (a i d) * y = 1 ∧ ‖y‖ ≤ (c ^ (p ^ (e i)))⁻¹)
    (hs' : ∀ i x, ‖s i x‖ ≤ ‖x‖)
    (split : ∀ (i : ℕ) (y : J i), ∃ x : ∀ j, H j, (∀ j, ‖x j‖ ≤ (c ^ 3)⁻¹ * ‖y‖) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → adj l r x j = 0) ∧ adj l r x i = y) :
    ∀ (y : powerBoundedSubring A) (hy : IsPseudoUniformizer (y : A)), Statement p y hy B := by
  have hp0 := hp.out.pos
  have hpc : c ^ (8 * p) ≤ c ^ p := pow_le_pow_of_le_one hc.le hc'.le (by omega)
  have hp2 : c ^ (8 * p) ≤ c ^ p * c ^ p := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hc.le hc'.le (by omega)
  have hpH (i) : ‖(p : H i)‖ ≤ c ^ (8 * p) := by
    rw [← map_natCast (algebraMap (E i) (H i)), hE, ← map_natCast (a i)]
    exact (((hbase _ _).mp le_rfl).2 i).trans hpA
  have hpJ (i) : ‖(p : J i)‖ ≤ c ^ (8 * p) := by
    rw [← map_natCast (l i)]
    exact (hl' i _).trans (hpH i)
  have hpW : ‖(p : W)‖ ≤ c ^ p := by
    rw [← map_natCast (algebraMap Z W), hZ, ← map_natCast z]
    exact ((hbase _ _).mp le_rfl).1.trans (hpA.trans hpc)
  have : IsIntegralPerfectoid p (powerBoundedSubring A) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  let ρ (i) := ((algebraMap (E i) (H i)).comp (a i)).comp (powerBoundedSubring A).subtype
  have hρ (i) (x : powerBoundedSubring A) : ‖ρ i x‖ ≤ 1 := by
    change ‖algebraMap (E i) (H i) (a i x)‖ ≤ 1
    rw [hE]
    exact (((hbase _ _).mp le_rfl).2 i).trans (hA x)
  have hmρ (i) (x : powerBoundedSubring A) : l i (ρ i x) = r i (ρ (i + 1) x) := by
    change l i (algebraMap _ _ (a i x)) = r i (algebraMap _ _ (a (i + 1) x))
    rw [← ha, ← ha, hmatch]
  have hdρ (i) : l i (ρ i d) = s i (L i (a i d)) := hl _ _
  have hpf (i) : ‖(p : J i)‖ ≤ c := (hpJ i).trans <|
    pow_le_of_le_one hc.le hc'.le (by omega)
  have weight := weights (p := p) hc hc' l r hl' hj hpf ρ hρ hmρ d e 6 hne
    (fun i ↦ by rw [hdρ]; exact (hs' i _).trans (hd₁ i)) (fun i ↦ by
      obtain ⟨y, hy, hy'⟩ := hd₂ i
      refine ⟨s i y, ?_, (hs' i _).trans hy'⟩
      rw [hdρ, ← map_mul, hy, map_one])
  have h6 : c ^ 6 * ((c ^ 3)⁻¹ * c⁻¹) = c ^ 2 := by field_simp
  have hq : c ^ 6 * ((c ^ 3)⁻¹ * c⁻¹) < 1 := h6.trans_lt (pow_lt_one₀ hc.le hc' (by decide))
  have hscale : (c ^ 3)⁻¹ * c⁻¹ * c ^ 6 ≤ c := by
    rw [mul_comm, h6]
    exact pow_le_of_le_one hc.le hc'.le (by decide)
  have hts : c ^ (8 * p) < (c ^ 6) ^ p := by
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hc hc' (by omega)
  intro y hy
  apply (statement_iff_target p G hi y hy).mpr
  exact target_of_cuts l r a z D hm hz hbase hE hZ s hs hl hr he hw hlg hrg w u v hc hc'
    hn hj hW hl' hr' f b ha hb hfg hbg hmatch π hfπ hbπ d hd hboundary
    (fun i ↦ (hpH i).trans hp2) (fun i ↦ (hpJ i).trans hp2) (by positivity) (by positivity)
    (by positivity) hq split weight (by positivity) (pow_le_of_le_one hc.le hc'.le (by decide))
    hscale hpW hpH hts

end ScottishTwenty.Shell
end
