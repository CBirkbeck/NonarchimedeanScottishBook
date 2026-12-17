module
public import LocalPerfectoid.Questions.Q20.WreathData

/-! # Equivariant algebra of all scalar twists -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

namespace Wreath

variable {A E D L : Type} [CommRing A] [CommRing E] [CommRing D] [CommRing L]
    [Algebra A E] [Algebra E D] [Algebra A D] [IsScalarTower A E D] [Algebra A L]
    (G H : Type) [Group G] [Group H] [MulSemiringAction G E] [SMulCommClass G A E]
    [MulSemiringAction H D] [SMulCommClass H E D] [SMulCommClass H A D]

local notation "W" => H ≀ᵣ G

variable (i : E →ₐ[A] L) (x : G → D →ₐ[A] L)
    (hx : ∀ t e, x t (algebraMap E D e) = i (t • e))

def label (t : G) : D →ₐ[A] (W → L) :=
  AlgHom.pi fun w : W ↦ (x (w.right * t)).comp
    (MulSemiringAction.toAlgHom A D (w.left (w.right * t)))

theorem translate (s w : W) (t : G) (b : D) :
    label G H x t b (w * s) = label G H x (s.right * t) (s.left (s.right * t) • b) w := by
  change x ((w.right * s.right) * t)
    ((w.left ((w.right * s.right) * t) * s.left (w.right⁻¹ * ((w.right * s.right) * t))) • b) =
    x (w.right * (s.right * t)) (w.left (w.right * (s.right * t)) • s.left (s.right * t) • b)
  rw [mul_assoc, inv_mul_cancel_left, mul_smul]

include hx in
omit [IsScalarTower A E D] [SMulCommClass G A E] in
theorem twist (t : G) (e : E) :
    label G H x t (algebraMap E D e) =
      label G H x 1 (algebraMap E D (t • e)) := by
  funext w
  change x (w.right * t) (w.left (w.right * t) • algebraMap E D e) =
    x (w.right * 1) (w.left (w.right * 1) • algebraMap E D (t • e))
  rw [smul_algebraMap, smul_algebraMap, hx, hx, mul_one, mul_smul]

def algebra := Algebra.adjoin A (Set.range fun y : G × D ↦ label G H x y.1 y.2)

local notation "R" => algebra G H x

def copy (t : G) : D →ₐ[A] R :=
  (label G H x t).codRestrict (R) fun b ↦ Algebra.subset_adjoin ⟨(t, b), rfl⟩

theorem action :
    ∃ (_ : MulSemiringAction W R), SMulCommClass W A (R) ∧
      ∀ (s : W) (t : G) b, s • copy G H x t b =
        copy G H x (s.right * t) (s.left (s.right * t) • b) := by
  let u (s : W) : (W → L) →ₐ[A] (W → L) :=
    AlgHom.pi fun k ↦ Pi.evalAlgHom A (fun _ : W ↦ L) (k * s)
  have h (s : W) : (R) ≤ (R).comap (u s) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨t, b⟩, rfl⟩
    change u s (label G H x t b) ∈ R
    have ht : u s (label G H x t b) =
        label G H x (s.right * t) (s.left (s.right * t) • b) :=
      funext fun w ↦ translate G H x s w t b
    rw [ht]
    exact (copy G H x _ _).property
  let v (s : W) : R →ₐ[A] R :=
    ((u s).comp (R).val).codRestrict (R) fun a ↦ h s a.property
  let act : MulSemiringAction W R := {
    smul s a := v s a
    one_smul a := Subtype.ext (funext fun k ↦ congrArg a.val (mul_one k))
    mul_smul s t a := Subtype.ext (funext fun k ↦ congrArg a.val (mul_assoc k s t).symm)
    smul_zero s := map_zero (v s)
    smul_add s := map_add (v s)
    smul_one s := map_one (v s)
    smul_mul s := map_mul (v s) }
  exact ⟨act, ⟨fun s a b ↦ map_smul (v s) a b⟩, fun s t b ↦
    Subtype.ext (funext fun w ↦ translate G H x s w t b)⟩

end Wreath
end ScottishTwenty.Solvable
end
