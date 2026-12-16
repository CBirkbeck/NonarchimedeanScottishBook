module

public import LocalPerfectoid.Questions.Q20.Coinduce
public import LocalPerfectoid.Questions.Q20.PrimePermutation

/-! # Transporting the one-operator test through coinduction -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation

open Function TauCeti TauCeti.Huber

variable {G H T U : Type} [Group G] [Group H] [CommRing T] [CommRing U]
    [MulSemiringAction G T] [MulSemiringAction H U] {p : ℕ}

/-- The fixed-point ideal inclusion descends across an equivariant
surjection. Only equivariance for the operator being tested is needed. -/
theorem OperatorMod.of_surjective {s : H} {g : G} {u : U} {t : T} (hs : OperatorMod p u s)
    (f : U →+* T) (hf : Surjective f) (ht : f u = t) (he : ∀ x : U, f (s • x) = g • f x) :
    OperatorMod p t g := by
  rw [operatorMod_iff] at hs ⊢
  intro J hJ htJ hw x
  obtain ⟨y,rfl⟩ := hf x
  have hJ' : (p:U) ∈ J.comap f := by rw [Ideal.mem_comap,map_natCast];exact hJ
  have htJ' : u ∈ J.comap f := by rw [Ideal.mem_comap,ht];exact htJ
  have hk (z : U) : (z - s • z)^p ∈ J.comap f := by
    rw [Ideal.mem_comap,map_pow,map_sub,he]
    exact hw _
  simpa only [Ideal.mem_comap,map_sub,he] using hs (J.comap f) hJ' htJ' hk y

variable {A B C : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

private def onLattice (f : C →ₐ[A] B) :
    plus A C →ₐ[powerBoundedSubring A] plus A B :=
  ((f.restrictScalars (powerBoundedSubring A)).comp (plus A C).val).codRestrict
    (plus A B) (fun z ↦ IsIntegral.map (f.restrictScalars (powerBoundedSubring A))
      (show IsIntegral (powerBoundedSubring A) z.val from z.property))

variable {w : powerBoundedSubring A} [MulSemiringAction G B] [SMulCommClass G A B]

theorem DifferenceAt.of_retract [MulSemiringAction H C] [SMulCommClass H A C]
    {s : H} {g : G} (hs : DifferenceAt p w C s)
    (f : C →ₐ[A] B) (j : B →ₐ[A] C) (hf : ∀ x, f (j x) = x)
    (he : ∀ x : C, f (s • x) = g • f x) : DifferenceAt p w B g := by
  let _ := latticeAction G A B
  let _ := latticeAction H A C
  exact OperatorMod.of_surjective (p := p) (t := parameter B w) (u := parameter C w) (s := s) (g := g)
    hs (onLattice f).toRingHom (fun x ↦ ⟨onLattice j x,Subtype.ext (hf x.val)⟩)
    ((onLattice f).commutes w) (fun x ↦ Subtype.ext (he x.val))

set_option maxHeartbeats 600000 in
/-- If the operator test holds universally for the image of an element
under a finite group embedding, it holds for the original element.
The larger action is tested on the product indexed by left cosets. -/
theorem OperatorCase.of_embedding [Finite H] (ρ : G →* H) (hi : Injective ρ)
    {g : G} (h : OperatorCase p w (ρ g)) : OperatorCase p w g := by
  intro D _ _ _ _ _ _ hin hs
  let I := H ⧸ ρ.range
  let i : I := QuotientGroup.mk (1:H)
  obtain ⟨act,hsm,hfix,he⟩ := Coinduce.product (A := A) (B := D) ρ hi
  have : Algebra.IsIntegral A (I → D) := Algebra.IsInvariant.isIntegral A (I → D) H
  have hin' : Injective (algebraMap A (I → D)) := fun a b hab ↦ hin (congrFun hab i)
  have hs' : SwanSeminormal (I → D) := by
    intro x y hxy
    choose z hz hz' using fun t ↦ hs (x t) (y t) (congrFun hxy t)
    exact ⟨z,funext hz,funext hz'⟩
  exact (h (I → D) hin' hs').of_retract (g := g)
    (Pi.evalAlgHom A (fun _ : I ↦ D) i) (Pi.constAlgHom A I D)
    (fun _ ↦ rfl) (he g)

end ScottishTwenty.Separation
end
