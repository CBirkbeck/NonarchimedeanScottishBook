module
public import LocalPerfectoid.Questions.Q20.ToBoundary
public import LocalPerfectoid.Questions.Q20.GluedTarget
public import LocalPerfectoid.Questions.Q20.ScaleContract

/-! # The uniform completion theorem from estimates on individual Laurent cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000


open Filter Solvable glued

variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B]
variable {W : Type} [NormedCommRing W]
    {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    (l : ∀ i, H i →+* J i) (r : ∀ i, H (i+1) →+* J i)
variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    [Algebra A B] [Algebra Z W]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    [∀ i, Algebra (E i) (H i)]
    (a : ∀ i, A →+* E i) (z : A →+* Z)
    {G : Type} [Group G] [∀ i, MulSemiringAction G (J i)] [MulSemiringAction G W]
    [∀ i, MulSemiringAction G (H i)]
variable {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i+1) →+* F i} {M : ℝ}
    [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]
    [∀ i, Algebra.IsInvariant (E i) (H i) G] [Algebra.IsInvariant Z W G]
variable (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (hz : Surjective z) (hbase : DetectsNorm a z)
    (hE : ∀ i x, ‖algebraMap (E i) (H i) x‖ = ‖x‖)
    (hZ : ∀ x, ‖algebraMap Z W x‖ = ‖x‖)
    (s : ∀ i, F i →+* J i) (hs : ∀ i, Injective (s i))
    (hl : ∀ i x, l i (algebraMap (E i) (H i) x) = s i (L i x))
    (hr : ∀ i x, r i (algebraMap (E (i+1)) (H (i+1)) x) = s i (R i x))
    [∀ i, SMulCommClass G (E i) (H i)] [SMulCommClass G Z W]
    (he : ∀ (g : G) i (x : H i), ‖g • x‖ ≤ ‖x‖)
    (hw : ∀ (g : G) (x : W), ‖g • x‖ ≤ ‖x‖)
    (hlg : ∀ (g : G) i x, l i (g • x) = g • l i x)
    (hrg : ∀ (g : G) i x, r i (g • x) = g • r i x)

include D hm hz hbase hE hZ hs hl hr he hw hlg hrg

variable [Algebra.IsIntegral A B] [MulSemiringAction G B]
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
    (hmatch : ∀ i y, l i (f i y) = r i (f (i+1) y))
    (π : B) (hfπ : ∀ i, f i π = ((w i).u:H i)) (hbπ : b π = (v.u:W))

include w u v hc hc' hn hj hW hl' hr' ha hb hfg hbg hmatch hfπ hbπ

/-- The infinite gluing, its topology, the descent of invariants and
the passage from the boundary to the global algebra are conclusions. -/
theorem target_of_cuts (d : A)
    (hd : Tendsto (fun i ↦ ‖a i d‖) atTop (𝓝 0)) (hboundary : BoundaryExtends p d b)
    (hpH : ∀ i, ‖(p:H i)‖ ≤ c^p * c^p) (hpJ : ∀ i, ‖(p:J i)‖ ≤ c^p * c^p)
    {N K q : ℝ} (hnn : 0 ≤ N) (hk : 0 ≤ K) (ht : 0 ≤ q) (hq : q * (N*K) < 1)
    (split : ∀ (i : ℕ) (y : J i), ∃ x : ∀ j, H j, (∀ j, ‖x j‖ ≤ N * ‖y‖) ∧
      (∀ j, i+1 < j → x j = 0) ∧ (∀ j, j < i → adj l r x j = 0) ∧ adj l r x i = y)
    (weight : ∀ i, ∃ (y : ∀ j, H j) (t : J i),
      (∀ j, ‖y j‖ ≤ 1) ∧ (∀ j, j ≤ i → l j (y j) = r j (y (j+1))) ∧
      l i (y i) * t = 1 ∧ ‖t‖ ≤ K ∧ ‖l (i+1) (y (i+1))‖ ≤ q)
    {σ t : ℝ} (hσ : 0 ≤ σ) (hsc : σ ≤ c) (hscale : N*K*σ ≤ c)
    (hpw : ‖(p:W)‖ ≤ c^p) (hpe : ∀ i, ‖(p:H i)‖ ≤ t) (hts : t < σ^p) :
    HasTarget p G A B := by
  have h (i) := Scale.norm_one_le (hn i)
  have k (i) := Scale.norm_one_le (hj i)
  have : IsTateRing (Corona H h) := (Corona.scale h w).tate hc'
  have : IsTateRing (Corona J k) := (Corona.scale k u).tate hc'
  have : IsPerfectoidTateRing p (Corona H h) := Corona.of_perfectoid w hc hc' hn h hpH
  have : IsPerfectoidTateRing p (Corona J k) := Corona.of_perfectoid u hc hc' hj k hpJ
  have hf (i) (x : A) : ‖f i (algebraMap A B x)‖ ≤ ‖x‖ := by
    rw [ha,hE]
    exact ((hbase x _).mp le_rfl).2 i
  have hd' : Tendsto (fun i ↦ ‖f i (algebraMap A B d)‖) atTop (𝓝 0) := by
    simpa only [ha,hE] using hd
  obtain ⟨θ,hθ,hred,htw,agree⟩ :=
    to_boundary h k hn f hf l r hl' hr' hmatch G he hw hfg d hd' b hbg hboundary
  have H₁ (i) : l i ((w i).u:H i) = r i ((w (i+1)).u:H (i+1)) := by
    rw [← hfπ,← hfπ,hmatch]
  have H₂ : Corona.red ((Box.scale h w).u:Box H h) = θ (v.u:W) := by
    rw [← hbπ,← hred]
    exact congrArg Corona.red (Box.ext fun i ↦ (hfπ i).symm)
  have : CompleteSpace (glued l r θ) := glued.complete l r θ hl' hr' hθ
  have : IsTateRing (glued l r θ) := (glued.scale l r θ w v H₁ H₂).tate hc'
  have : IsPerfectoidTateRing p (glued l r θ) :=
    glued.perfectoid w hc hc' hn l r θ hl' hr' v H₁ H₂ k hj hW hθ agree
      hnn hk ht hq split weight hσ hsc hscale hpw hpe hts
  exact glued_target l r a z D hm hz hbase hE hZ s hs hl hr he hw hlg hrg θ htw
    (Box.sections h hn f hf) b (fun x i ↦ hmatch i x) hred ha hb

end ScottishTwenty.Shell
end
