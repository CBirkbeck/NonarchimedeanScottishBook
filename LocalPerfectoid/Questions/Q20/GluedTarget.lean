module
public import LocalPerfectoid.Questions.Q20.GluedAction
public import LocalPerfectoid.Questions.Q20.GluedFixed
public import LocalPerfectoid.Questions.Q20.TargetReduction

/-! # The fixed ring of the perfectoid target from Laurent gluing -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


open Filter Solvable glued

variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B]
variable {W : Type} [NormedCommRing W]
    {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    {h : ∀ i, ‖(1:H i)‖ ≤ 1} (l : ∀ i, H i →+* J i) (r : ∀ i, H (i+1) →+* J i)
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

/-- The algebra map and its topology are obtained from the component
maps of B, with no topology imposed on B. -/
theorem glued_target (θ : W →+* Corona H h)
    [CompleteSpace (glued l r θ)] [IsTateRing (glued l r θ)]
    [IsPerfectoidTateRing p (glued l r θ)]
    (ht : ∀ (g : G) x, θ (g • x) = Corona.act G he h g (θ x))
    (f : B →+* Box H h) (b : B →+* W)
    (hmatch : ∀ x i, l i (Box.eval i (f x)) = r i (Box.eval (i+1) (f x)))
    (hθ : ∀ x, Corona.red (f x) = θ (b x))
    (ha : ∀ i x, Box.eval i (f (algebraMap A B x)) = algebraMap (E i) (H i) (a i x))
    (hb : ∀ x, b (algebraMap A B x) = algebraMap Z W (z x)) :
    HasTarget p G A B := by
  let P := glued l r θ
  let j := glued.pair l r θ f b hmatch hθ
  let α := (j.comp (algebraMap A B)).toAlgebra
  let e : B →ₐ[A] P := { j with commutes' := fun _ ↦ rfl }
  obtain ⟨act,hcont,h₁,h₂⟩ := glued.continuous_action l r θ G he hw hlg hrg ht
  have sm : SMulCommClass G A P := glued.scalar_comm l r θ a z ha hb h₁ h₂
  obtain ⟨hemb,inv⟩ := glued.fixed l r θ a z ha hb h₁ h₂ D hm hz hbase hE hZ s hs hl hr
  exact ⟨P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,α,act,hcont,sm,inv,hemb.isEmbedding,⟨e⟩⟩

end ScottishTwenty.Shell
end
