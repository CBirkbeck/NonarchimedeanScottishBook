module
public import LocalPerfectoid.Questions.Q20.GluedProjection

/-! # The fixed ring of the bounded shell pullback -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.glued
open Function

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000

variable {W : Type} [NormedCommRing W]
    {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    {h : ∀ i, ‖(1:H i)‖ ≤ 1} (l : ∀ i, H i →+* J i) (r : ∀ i, H (i+1) →+* J i)
    (θ : W →+* Corona H h)


variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    [aa : Algebra A (glued l r θ)] [Algebra Z W]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    [∀ i, Algebra (E i) (H i)]
    (a : ∀ i, A →+* E i) (z : A →+* Z)
    (ha : ∀ i x, shellMap l r θ i (algebraMap A (glued l r θ) x) = algebraMap (E i) (H i) (a i x))
    (hw : ∀ x, closedMap l r θ (algebraMap A (glued l r θ) x) = algebraMap Z W (z x))
    {G : Type} [Group G] [ag : MulSemiringAction G (glued l r θ)] [MulSemiringAction G W]
    [∀ i, MulSemiringAction G (H i)]
    (he : ∀ i (g : G) x, shellMap l r θ i (g • x) = g • shellMap l r θ i x)
    (hb : ∀ (g : G) x, closedMap l r θ (g • x) = g • closedMap l r θ x)

include ha hw he hb in
/-- Scalar compatibility is detected coordinatewise. -/
theorem scalar_comm [∀ i, SMulCommClass G (E i) (H i)] [SMulCommClass G Z W] :
    SMulCommClass G A (glued l r θ) := by
  constructor
  intro g c x
  apply (detects l r θ).ext
  · rw [hb,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hw,hb,
      ←Algebra.smul_def,←Algebra.smul_def,smul_comm g]
  · intro i
    rw [he,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,ha,he,
      ←Algebra.smul_def,←Algebra.smul_def,smul_comm g]

variable {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i+1) →+* F i} {M : ℝ}
    [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]
    [∀ i, Algebra.IsInvariant (E i) (H i) G] [Algebra.IsInvariant Z W G]

include ha hw he hb in
/-- The base embeds isometrically and every fixed element of the actual
pullback lies in its image. The prescribed boundary map θ need not be
injective or surjective. -/
theorem fixed (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (hz : Surjective z) (hbase : DetectsNorm a z)
    (hE : ∀ i x, ‖algebraMap (E i) (H i) x‖ = ‖x‖)
    (hZ : ∀ x, ‖algebraMap Z W x‖ = ‖x‖)
    (s : ∀ i, F i →+* J i) (hs : ∀ i, Injective (s i))
    (hl : ∀ i x, l i (algebraMap (E i) (H i) x) = s i (L i x))
    (hr : ∀ i x, r i (algebraMap (E (i+1)) (H (i+1)) x) = s i (R i x)) :
    Isometry (algebraMap A (glued l r θ)) ∧ Algebra.IsInvariant A (glued l r θ) G := by
  have T : Projection a z (shellMap l r θ) (closedMap l r θ) := ⟨hbase,detects l r θ,ha,hw,hE⟩
  exact ⟨T.isometry hZ,T.invariant D hm hz (vanishing l r θ) he hb s hs l r hl hr
    (fun x ↦ x.property.1)⟩

end ScottishTwenty.Shell.glued
end
