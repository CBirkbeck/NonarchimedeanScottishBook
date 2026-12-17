module
public import LocalPerfectoid.Questions.Q20.SwanAscent
import Mathlib.Tactic.Ring

/-! # An integral Swan extension preserving the trace of a group action -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Polynomial SwanAscent Descent

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (B : Subalgebra A R)
local notation "j" => algebraMap A R

/-- Membership in the image of the original algebra on the reduced fibre. -/
def Lift (q : Ideal A) (x : R) : Prop :=
  ∃ s : A, s ∉ q ∧ ∃ b : B, j s * x - b.val ∈ (q.map j).radical

variable {B} {q : Ideal A} [hq : q.IsPrime] {x y : R}

lemma lift_mem (hx : x ∈ B) : Lift B q x :=
  ⟨1, hq.one_notMem, ⟨x, hx⟩, by simp⟩

lemma Lift.add (hx : Lift B q x) (hy : Lift B q y) : Lift B q (x + y) := by
  obtain ⟨s, hs, b, hb⟩ := hx
  obtain ⟨t, ht, c, hc⟩ := hy
  refine ⟨s * t, fun h ↦ (hq.mem_or_mem h).elim hs ht,
    algebraMap A B t * b + algebraMap A B s * c, ?_⟩
  let I := (q.map j).radical
  change j (s * t) * (x + y) - (j t * b.val + j s * c.val) ∈ I
  rw [map_mul]
  convert I.add_mem (I.mul_mem_left (j t) hb) (I.mul_mem_left (j s) hc) using 1
  ring

lemma Lift.mul (hx : Lift B q x) (hy : Lift B q y) : Lift B q (x * y) := by
  obtain ⟨s, hs, b, hb⟩ := hx
  obtain ⟨t, ht, c, hc⟩ := hy
  refine ⟨s * t, fun h ↦ (hq.mem_or_mem h).elim hs ht, b * c, ?_⟩
  let I := (q.map j).radical
  change j (s * t) * (x * y) - b.val * c.val ∈ I
  rw [map_mul]
  convert I.add_mem (I.mul_mem_left (j t * y) hb) (I.mul_mem_left b.val hc) using 1
  ring

lemma Lift.poly (hx : Lift B q x) (P : A[X]) : Lift B q (aeval x P) := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact lift_mem (B.algebraMap_mem a)
  | add _ _ hi hj => rw [map_add]; exact hi.add hj
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih.mul hx

lemma Lift.clear {s : A} (hs : s ∉ q) (hy : Lift B q y)
    (h : j s * x + y ∈ (q.map j).radical) : Lift B q x := by
  obtain ⟨t, ht, b, hb⟩ := hy
  refine ⟨t * s, fun h ↦ (hq.mem_or_mem h).elim ht hs, -b, ?_⟩
  let I := (q.map j).radical
  change j (t * s) * x - -b.val ∈ I
  rw [map_mul]
  convert I.sub_mem (I.mul_mem_left (j t) h) hb using 1
  ring

variable (B)

def ring : Subalgebra A R where
  carrier := {x | ∀ q : Ideal A, q.IsPrime → Lift B q x}
  algebraMap_mem' a _ _ := lift_mem (B.algebraMap_mem a)
  add_mem' hx hy q h := (hx q h).add (hy q h)
  mul_mem' hx hy q h := (hx q h).mul (hy q h)

theorem le : B ≤ ring B := fun _ h _ _ ↦ lift_mem h

theorem swan [Algebra.IsIntegral A R] (h : SwanSeminormal R) :
    SwanSeminormal (ring B) := by
  intro a b he
  obtain ⟨z, hz, hz'⟩ := h a.val b.val (congrArg Subtype.val he)
  refine ⟨⟨z, ?_⟩, Subtype.ext hz, Subtype.ext hz'⟩
  intro q hq
  obtain ⟨s, P, hs, hP⟩ := recover q (Algebra.IsIntegral.isIntegral (R := A) a.val)
    (fun _ : Unit ↦ AlgHom.id A R) (fun _ ↦ z) (fun _ ↦ hz)
  have h₁ := hP ()
  rw [hz'] at h₁
  exact Lift.clear hs ((b.property q hq).mul ((a.property q hq).poly P)) h₁

end ScottishTwenty.Envelope
end
