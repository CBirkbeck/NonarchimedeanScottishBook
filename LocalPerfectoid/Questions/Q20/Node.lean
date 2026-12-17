module
public import LocalPerfectoid.Questions.Q20.TraceSplit

/-! # Iterating full Kummer algebras, lattices and linear projections -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer
open Data Polynomial
open Algebra (trace)

universe u

/-- A single ring in the Kummer tower with its integral subring and the
base map. The lattice map need not be injective at level zero. -/
structure Node {p : ℕ} {S : Type u} [CommRing S] (D : Data p S)
    (R : Type u) [CommRing R] [Algebra S R] (cut : ℕ) where
  A : Type u
  L : Type u
  [ringA : CommRing A]
  [nontriv : Nontrivial A]
  [ringL : CommRing L]
  punit : IsUnit (p : A)
  data : Data p L
  i : S →+* L
  integral : i.IsIntegral
  roots : ∀ n, data.t n = i (D.t n)
  ψ : L →+* A
  g : R →+* A
  square : ∀ a, ψ (i a) = g (algebraMap S R a)
  z : Lˣ
  proj : A → R

namespace Node
attribute [instance] ringA ringL nontriv

variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    {cut : ℕ} {D : Data p S} (N : Node D R cut)

omit hp in
def start [Nontrivial R] (D : Data p S) (hu : IsUnit (p : R)) (x : Sˣ)
    (cut : ℕ) : Node D R cut where
  A := R
  L := S
  punit := hu
  data := D
  i := RingHom.id S
  integral := fun a ↦ (RingHom.id S).isIntegralElem_map (x := a)
  roots := fun _ ↦ rfl
  ψ := algebraMap S R
  g := RingHom.id R
  square := fun _ ↦ rfl
  z := x
  proj := id

abbrev Y := full p N.ψ N.z
abbrev y : N.Y := generator p N.ψ N.z
abbrev base := algebraMap N.A N.Y
abbrev lift := N.base.comp N.ψ
abbrev newL := N.data.lattice N.lift N.z N.y
abbrev nextMap := N.data.baseMap N.lift N.z N.y
abbrev x := N.ψ N.z.val

omit hp in
lemma y_pow : N.y ^ p = N.lift N.z.val := generator_pow _ _

omit hp in
lemma unit_p : IsUnit (p : N.Y) := by rw [← map_natCast N.base]; exact N.punit.map _

lemma injective : Function.Injective N.base := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C _ hp.out.ne_zero)
  rw [degree_eq_natDegree (monic_X_pow_sub_C _ hp.out.ne_zero).ne_zero, natDegree_X_pow_sub_C]
  exact_mod_cast hp.out.pos

lemma root_unit : IsUnit (⟨N.y, N.data.mem_root hp.out N.lift N.z N.y N.unit_p⟩ : N.newL) := by
  obtain ⟨w, hw, he⟩ := N.data.inverse_mem hp.out N.lift N.z N.y N.unit_p N.y_pow
  exact IsUnit.of_mul_eq_one ⟨w, hw⟩ (Subtype.ext he)

def extend (P : N.Y → N.A) : Node D R cut where
  A := N.Y
  L := N.newL
  nontriv := N.injective.nontrivial
  punit := N.unit_p
  data := N.data.next N.lift N.z N.y hp.out N.unit_p N.y_pow
  i := N.nextMap.comp N.i
  integral := RingHom.IsIntegral.trans _ _ N.integral
    (N.data.integral hp.out N.lift N.z N.y N.unit_p N.y_pow)
  roots n := congrArg N.nextMap (N.roots n)
  ψ := N.newL.subtype
  g := N.base.comp N.g
  square a := congrArg N.base (N.square a)
  z := N.root_unit.unit
  proj := N.proj ∘ P

theorem trace_exists (m : ℕ) (hm : 0 < m) :
    ∃ v : N.Y, trace N.A N.Y v = 1 ∧
      N.lift (N.i (D.t m)) * v ∈ N.newL := by
  rw [← N.roots m]
  obtain ⟨v, hv, h⟩ := N.data.adjoin_trace_one hp.out N.ψ N.z N.punit m hm
  rw [Algebra.smul_def] at h
  exact ⟨v, hv, h⟩

def weight (n : ℕ) := (N.trace_exists (cut + 1 + n + 1) (by omega)).choose
def weighted (n : ℕ) (x : N.Y) := trace N.A N.Y (N.weight n * x)
def next (n : ℕ) := N.extend (N.weighted n)

lemma trace_weight (n : ℕ) : trace N.A N.Y (N.weight n) = 1 :=
  (N.trace_exists (cut + 1 + n + 1) (by omega)).choose_spec.1

lemma weight_mem (n : ℕ) : N.lift (N.i (D.t (cut + 1 + n + 1))) * N.weight n ∈ N.newL :=
  (N.trace_exists (cut + 1 + n + 1) (by omega)).choose_spec.2

lemma next_base (n : ℕ) (a : N.A) :
    (N.next n).proj (N.base a) = N.proj a := by
  change N.proj (trace N.A N.Y (N.weight n * algebraMap N.A N.Y a)) = _
  rw [mul_comm, ← Algebra.smul_def, map_smul, N.trace_weight, smul_eq_mul, mul_one]

lemma next_x (n : ℕ) : (N.next n).x = N.y := rfl
lemma next_g (n : ℕ) (r : R) : (N.next n).g r = N.base (N.g r) := rfl

end Node
end ScottishTwenty.Kummer
end
