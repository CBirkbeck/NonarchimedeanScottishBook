module
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.TwentyDescentCover
import Mathlib.Tactic.Ring

/-! # The bounded collision ring of an equivariant finite family -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {P ι : Type} [CommRing P] (x : ι → P)

def collision : Subalgebra P (ι → P) where
  carrier := {y | ∀ i j, y i - y j ∈ (Ideal.span {x i - x j}).radical}
  algebraMap_mem' a i j := by change a - a ∈ _; rw [sub_self]; exact Ideal.zero_mem _
  add_mem' := by
    intro a b ha hb i j
    change a i + b i - (a j + b j) ∈ _
    rw [add_sub_add_comm]
    exact Ideal.add_mem _ (ha i j) (hb i j)
  mul_mem' := by
    intro a b ha hb i j
    change a i * b i - a j * b j ∈ _
    rw [show a i * b i - a j * b j = b i * (a i - a j) + a j * (b i - b j) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ha i j)) (Ideal.mul_mem_left _ _ (hb i j))

theorem collision_square : Split.SquareCube (collision x) := by
  intro y ha hb i j
  let I := Ideal.span {x i - x j}
  have h₂ : y i ^ 2 - y j ^ 2 ∈ I.radical := ha i j
  have h₃ : y i ^ 3 - y j ^ 3 ∈ I.radical := hb i j
  apply I.radical_isRadical
  refine ⟨3, ?_⟩
  rw [show (y i - y j) ^ 3 = 4 * (y i ^ 3 - y j ^ 3) - 3 * (y i + y j) * (y i ^ 2 - y j ^ 2) by
    ring]
  exact I.radical.sub_mem (Ideal.mul_mem_left _ _ h₃) (Ideal.mul_mem_left _ _ h₂)

variable [UniformSpace P] [IsTopologicalRing P] [IsTateRing P] [Fintype ι]
    {G : Type} [Group G] [MulSemiringAction G P] [MulAction G ι]
    (hx : ∀ (g : G) i, g • x i = x (g • i))
    (hP : ∀ (g : G) (a : P), a ∈ powerBoundedSubring P → g • a ∈ powerBoundedSubring P)

include hx hP in
lemma rotate_mem (y : plus P (collision x)) (g : G) :
    ∃ z : plus P (collision x), ∀ i, z.val.val i = g • y.val.val (g⁻¹ • i) := by
  let z : ι → P := fun i ↦ g • y.val.val (g⁻¹ • i)
  have hz : z ∈ collision x := by
    intro i j
    obtain ⟨n, hn⟩ := y.val.property (g⁻¹ • i) (g⁻¹ • j)
    have h := map_dvd (MulSemiringAction.toRingHom G P g) (Ideal.mem_span_singleton.mp hn)
    rw [map_sub, map_pow, map_sub] at h
    change g • x _ - g • x _ ∣ (z i - z j) ^ n at h
    rw [hx, hx, smul_inv_smul, smul_inv_smul] at h
    exact ⟨n, Ideal.mem_span_singleton.mpr h⟩
  exact ⟨⟨⟨z, hz⟩, (Split.mem_plus _ _).mpr fun i ↦ hP g _ ((Split.mem_plus _ _).mp y.property _)⟩,
    fun i ↦ rfl⟩

def rotate (hx : ∀ (g : G) i, g • x i = x (g • i))
    (hP : ∀ (g : G) (a : P), a ∈ powerBoundedSubring P → g • a ∈ powerBoundedSubring P)
    (g : G) (y : plus P (collision x)) := (rotate_mem x hx hP y g).choose

theorem rotate_apply (g : G) (y : plus P (collision x)) (i : ι) :
    (rotate x hx hP g y).val.val i = g • y.val.val (g⁻¹ • i) :=
  (rotate_mem x hx hP y g).choose_spec i

@[instance_reducible] def collisionAction (hx : ∀ (g : G) i, g • x i = x (g • i))
    (hP : ∀ (g : G) (a : P), a ∈ powerBoundedSubring P → g • a ∈ powerBoundedSubring P) :
    MulSemiringAction G (plus P (collision x)) where
  smul := rotate x hx hP
  one_smul y := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    change (rotate _ hx hP 1 y).val.val i = _
    rw [rotate_apply, one_smul, inv_one, one_smul]
  mul_smul g h y := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    change (rotate _ hx hP (g * h) y).val.val i = (rotate _ hx hP g (rotate _ hx hP h y)).val.val i
    rw [rotate_apply, rotate_apply, rotate_apply, mul_inv_rev, mul_smul, mul_smul]
  smul_zero g := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    exact (rotate_apply x hx hP g 0 i).trans (smul_zero g)
  smul_one g := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    exact (rotate_apply x hx hP g 1 i).trans (smul_one g)
  smul_add g y z := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    change (rotate _ hx hP g (y + z)).val.val i =
      (rotate _ hx hP g y).val.val i + (rotate _ hx hP g z).val.val i
    rw [rotate_apply, rotate_apply, rotate_apply]
    exact smul_add g _ _
  smul_mul g y z := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    change (rotate _ hx hP g (y * z)).val.val i =
      (rotate _ hx hP g y).val.val i * (rotate _ hx hP g z).val.val i
    rw [rotate_apply, rotate_apply, rotate_apply]
    exact smul_mul' g _ _

end ScottishTwenty.Descent
end
