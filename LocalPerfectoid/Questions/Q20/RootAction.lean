module
public import LocalPerfectoid.Questions.Q20.ActionAny
public import Mathlib.RingTheory.AdjoinRoot

/-! # The scalar action on an adjoined root -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (G : Type) [Group G] [MulSemiringAction G R] [SMulCommClass G A R]
    (F : A[X])

local notation "D" => AdjoinRoot (F.map (algebraMap A R))
local notation "Q" => F.map (algebraMap A R)

variable (R) in
def root_map : AdjoinRoot F →ₐ[A] AdjoinRoot (F.map (algebraMap A R)) :=
  AdjoinRoot.mapAlgHom (Algebra.ofId A R) F _ dvd_rfl

theorem root_map_injective (hi : Injective (algebraMap A R)) (hF : F.Monic) :
    Injective (root_map R F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (Polynomial.map_dvd_map _ hi hF).mp
  apply AdjoinRoot.mk_eq_zero.mp
  change AdjoinRoot.map (algebraMap A R) F (Q) dvd_rfl (AdjoinRoot.mk F g) = 0 at hz
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,←Polynomial.eval₂_map,
    ←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq] at hz
  exact hz

theorem root_action :
    ∃ (_ : MulSemiringAction G (D)),
      (∀ (s : G) (r : R), s • AdjoinRoot.of (Q) r = AdjoinRoot.of (Q) (s • r)) ∧
      (∀ s : G, s • AdjoinRoot.root (Q) = AdjoinRoot.root (Q)) ∧
      (∀ (s : G) (x : AdjoinRoot F), s • root_map R F x = root_map R F x) := by
  let ψ := MulSemiringAction.toRingHom G R
  have hd (s : G) : (Q) ∣ (Q).map (ψ s) := by
    rw [Polynomial.map_map,show (ψ s).comp (algebraMap A R) = algebraMap A R from
      RingHom.ext (smul_algebraMap s)]
  let u (s : G) := AdjoinRoot.map (ψ s) (Q) (Q) (hd s)
  have hu (s : G) (r : R) : u s (AdjoinRoot.of (Q) r) = AdjoinRoot.of (Q) (s • r) :=
    AdjoinRoot.map_of _ _ _ _ _
  have hx (s : G) : u s (AdjoinRoot.root (Q)) = AdjoinRoot.root (Q) :=
    AdjoinRoot.map_root _ _ _ _
  have h1 : u 1 = RingHom.id (D) := by
    apply AdjoinRoot.ringHom_ext _ (hx _)
    exact RingHom.ext fun r ↦ (hu _ r).trans (congrArg _ (one_smul _ _))
  have hm (s t : G) : u (s*t) = (u s).comp (u t) := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext fun r ↦ by simp only [RingHom.comp_apply,hu,mul_smul]
    · rw [RingHom.comp_apply,hx,hx,hx]
  let act : MulSemiringAction G (D) := {
    smul g x := u g x
    one_smul x := DFunLike.congr_fun h1 x
    mul_smul g h x := DFunLike.congr_fun (hm g h) x
    smul_zero g := map_zero (u g)
    smul_add g := map_add (u g)
    smul_one g := map_one (u g)
    smul_mul g := map_mul (u g) }
  refine ⟨act,hu,hx,?_⟩
  intro s x
  let i := AdjoinRoot.map (algebraMap A R) F (Q) dvd_rfl
  have he : (u s).comp i = i := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      simp only [RingHom.comp_apply,i,AdjoinRoot.map_of,hu,smul_algebraMap]
    · rw [RingHom.comp_apply]
      unfold i
      rw [AdjoinRoot.map_root,hx]
  exact DFunLike.congr_fun he x

end ScottishTwenty.SwanObject
end
