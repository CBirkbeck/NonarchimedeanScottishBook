module
public import LocalPerfectoid.Questions.Q20.SwanInvariants
public import LocalPerfectoid.Questions.Q20.RootAction

/-! # Finite invariant scalar extension for seminormalized root algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

section

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G R] [Algebra.IsInvariant A R G]
    (F : A[X])

local notation "Q" => F.map (algebraMap A R)
local notation "D" => AdjoinRoot (Q)

theorem root_orbit [MulSemiringAction G (D)]
    (hs : ∀ (s : G) (r : R), s • AdjoinRoot.of (Q) r = AdjoinRoot.of (Q) (s • r))
    (hx : ∀ s : G, s • AdjoinRoot.root (Q) = AdjoinRoot.root (Q))
    (K : Type) [Field K] (f g : D →+* K)
    (h : f.comp (root_map R F).toRingHom = g.comp (root_map R F).toRingHom) :
    ∃ s : G, ∀ z, f z = g (s • z) := by
  have hh (x) : f (AdjoinRoot.map (algebraMap A R) F (Q) dvd_rfl x) =
      g (AdjoinRoot.map (algebraMap A R) F (Q) dvd_rfl x) := DFunLike.congr_fun h x
  have hv : (f.comp (AdjoinRoot.of (Q))).comp (algebraMap A R) =
      (g.comp (AdjoinRoot.of (Q))).comp (algebraMap A R) := by
    exact RingHom.ext fun a ↦ by simpa only [RingHom.comp_apply,AdjoinRoot.map_of] using hh (AdjoinRoot.of F a)
  obtain ⟨s,he⟩ := Vertical.conjugate G (A := A) _ _ hv
  have eq : f = g.comp (MulSemiringAction.toRingHom G (D) s) := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun r ↦ ?_
      change f (AdjoinRoot.of (Q) r) = g (s • AdjoinRoot.of (Q) r)
      rw [hs]
      exact he r
    · change f (AdjoinRoot.root (Q)) = g (s • AdjoinRoot.root (Q))
      rw [hx]
      simpa only [AdjoinRoot.map_root] using hh (AdjoinRoot.root F)
  exact ⟨s,DFunLike.congr_fun eq⟩

end

variable {A R : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing R] [Algebra A R]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G R] [SMulCommClass G A R]
    [Algebra.IsInvariant A R G] (hi : Injective (algebraMap A R))
    (F : A[X])

local notation "Q" => F.map (algebraMap A R)
local notation "D" => AdjoinRoot (Q)
local notation "B" => (ring (AdjoinRoot F))
local notation "E" => (ring (D))

include p hi in
/-- Taking invariants of the seminormalized root algebra after extending
scalars recovers exactly the seminormalized root algebra over the original
base. The scalar extension carries no topology. -/
theorem root_invariants (hF : F.Monic)
    [Algebra A (B)] [IsScalarTower A (AdjoinRoot F) (B)]
    [Algebra R (E)] [IsScalarTower R (D) (E)]
    [Algebra A (E)] [IsScalarTower A R (E)] :
    ∃ (i : B →ₐ[A] E) (_ : MulSemiringAction G (E)) (_ : SMulCommClass G A (E)),
      Injective i ∧ (∀ x : E, (∀ g : G, g • x = x) ↔ x ∈ i.range) ∧
        (∀ (g : G) (r : R), g • algebraMap R (E) r = algebraMap R (E) (g • r)) := by
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  have : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
  have : Module.Finite R (D) := (hF.map _).finite_adjoinRoot
  have : Algebra.IsIntegral A (B) := Algebra.IsIntegral.trans (AdjoinRoot F)
  have : Algebra.IsIntegral R (E) := Algebra.IsIntegral.trans (D)
  have : Algebra.IsIntegral A (E) := Algebra.IsIntegral.trans R
  have : IsScalarTower A (D) (E) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A R (D),←IsScalarTower.algebraMap_apply R (D) (E),
      ←IsScalarTower.algebraMap_apply A R (E)]
  let j := root_map R F
  let e := IsScalarTower.toAlgHom A (AdjoinRoot F) (B)
  let k := IsScalarTower.toAlgHom A (D) (E)
  obtain ⟨act,hs,hx,hfix⟩ := root_action (R := R) G F
  obtain ⟨i,act',hc,hi',hiff,hact,_⟩ := invariant_change j (root_map_injective F hi hF) e k
    (subintegral _) (subintegral _) (swan _) (swan _) (Descent.integral_perfect_residue p A)
    hfix (root_orbit G F hs hx)
  refine ⟨i,act',hc,hi',hiff,?_⟩
  intro g r
  have he (r : R) : algebraMap R (E) r = k (AdjoinRoot.of (Q) r) :=
    IsScalarTower.algebraMap_apply R (D) (E) r
  rw [he,hact,hs,←he]

end ScottishTwenty.SwanObject
end
