module
public import LocalPerfectoid.Questions.Q20.FibreExtension
public import LocalPerfectoid.Questions.Q20.Envelope

/-! # A concrete seminormalization, with its mapping property -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open Descent SwanAscent

variable (C : Type) [CommRing C]
local instance (q : Primes C) : q.val.IsPrime := q.property

namespace SwanObject
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

def Ambient := integralClosure C (Points C)
instance : Algebra.IsIntegral C (Ambient C) := by unfold Ambient;infer_instance
def ring := Envelope.ring (⊥ : Subalgebra C (Ambient C))

local notation "R" => Ambient C
local notation "S" => ring C

theorem swan : SwanSeminormal (S) := by
  apply Envelope.swan
  intro a b he
  choose z hz hz' using fun q : Primes C ↦ field_root
    (a.val q) (b.val q) (congrArg (fun w : R ↦ w.val q) he)
  have he₁ : (z : Points C)^2=a.val := funext hz
  have he₂ : (z : Points C)^3=b.val := funext hz'
  have hi : IsIntegral C z := IsIntegral.of_pow (by decide : 0<2) (by rw [he₁];exact a.property)
  exact ⟨⟨z,hi⟩,Subtype.ext he₁,Subtype.ext he₂⟩

private theorem sub {D : Type} [CommRing D] [Algebra C D] [Algebra.IsIntegral C D]
    (h : ∀ c, algebraMap C D c=0 → IsNilpotent c) :
    Subintegral (algebraMap C (Envelope.ring (⊥ : Subalgebra C D))) := by
  refine ⟨fun _ ↦ Algebra.IsIntegral.isIntegral _,fun c hc ↦ h c (congrArg Subtype.val hc),?_⟩
  intro q hq x
  apply ScalarFibre.restrict (Envelope.ring (⊥ : Subalgebra C D))
  obtain ⟨s,hs,b,hb⟩ := x.property q hq
  obtain ⟨a,ha⟩ := Algebra.mem_bot.mp b.property
  rw [← ha] at hb
  exact ⟨s,a,hs,hb⟩

theorem subintegral : Subintegral (C := C) (B := ↥(S)) (algebraMap C (S)) := by
  apply sub C (D := ↥(R))
  intro x hx
  have h : x ∈ (⊥ : Ideal C).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro q ⟨_,hq⟩
    apply Ideal.algebraMap_residueField_eq_zero.mp
    exact congrArg (fun z : R ↦ z.val ⟨q,hq⟩) hx
  exact h

theorem universal {P : Type} [CommRing P] (hs : SwanSeminormal P) (f : C →+* P) :
    ∃! g : S →+* P, g.comp (algebraMap C (S)) = f :=
  (subintegral C).lift hs f

end SwanObject
end ScottishTwenty
end
