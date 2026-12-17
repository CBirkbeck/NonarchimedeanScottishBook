module

public import LocalPerfectoid.Questions.Q30.ZeroSection

/-!
# The order of vanishing defined by the ambient disc

All coefficient bounds here use the actual interval norm. The extra
vanishing condition on the quotients lets the generator calculation
also identify every power of the zero-section ideal.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc PairedLift IsUltrametricDist
variable {F : Type} [Field F] {l r : ℝ} {n : ℕ}

def vanish (F : Type) [Field F] (l r : ℝ) (n : ℕ) : Ideal (Piece F l r) where
  carrier := {x | ∀ k < n, entry k x.val = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := by
    intro x y hx hy k hk
    rw [Subring.coe_add,map_add,hx k hk,hy k hk,add_zero]
  smul_mem' := by
    intro x y hy k hk
    rw [smul_eq_mul,Subring.coe_mul,entry_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have ht := Finset.mem_antidiagonal.mp hij
    rw [hy ij.2 (by omega),mul_zero]

theorem mem_vanish (x : Piece F l r) :
    x ∈ vanish F l r n ↔ ∀ k < n, entry k x.val = 0 := Iff.rfl

theorem vanish_succ (x y : Piece F l r) (hx : zeroSection F l r x = 0)
    (hy : y ∈ vanish F l r n) : x*y ∈ vanish F l r (n+1) := by
  intro k hk
  rw [Subring.coe_mul,entry_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have ht := Finset.mem_antidiagonal.mp hij
  by_cases hi : ij.1 = 0
  · change entry 0 x.val = 0 at hx
    rw [hi,hx,zero_mul]
  rw [hy ij.2 (by omega),mul_zero]

theorem vanish_X {x : Piece F l r} (h : variableX F l r * x ∈ vanish F l r (n+1)) :
    x ∈ vanish F l r n := by
  intro k hk
  have he := h (k+1) (Nat.succ_lt_succ hk)
  change entry (k+1) (X * x.val) = 0 at he
  rwa [mul_comm,entry_mul_X] at he

theorem power_le_vanish (n : ℕ) :
    RingHom.ker (zeroSection F l r) ^ n ≤ vanish F l r n := by
  induction n with
  | zero => exact fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [pow_succ']
    exact Ideal.mul_le.mpr fun x hx y hy ↦ vanish_succ x y hx (ih hy)

abbrev finiteRoots (hl : l < b) : Fintype (Free l) := (finite_free hl).fintype

def Represents (hl : l < b) (n : ℕ) (x : Piece F l r) : Prop :=
  let _ := finiteRoots hl
  ∃ c : Option (Free l) → Piece F l r, x = ∑ i, generator F l r i * c i ∧
    ∀ i, c i ∈ vanish F l r n ∧ ‖c i‖ ≤ ‖x‖

theorem represents_add (hl : l < b) (x : Piece F l r) (i : Option (Free l))
    (y : Piece F l r) (hy : y ∈ vanish F l r n) (hn : ‖y‖ ≤ ‖x‖)
    (hz : ‖x - generator F l r i * y‖ ≤ ‖x‖)
    (he : Represents hl n (x - generator F l r i * y)) :
    Represents hl n x := by
  classical
  let := finiteRoots hl
  obtain ⟨c,hc,hc'⟩ := he
  let d (j : Option (Free l)) : Piece F l r := if j = i then y else 0
  have hd : ∑ j, generator F l r j * d j = generator F l r i * y := by
    simp [d,mul_ite]
  refine ⟨fun j ↦ c j + d j,?_,fun j ↦ ?_⟩
  · simp only [mul_add,Finset.sum_add_distrib,hd,← hc,sub_add_cancel]
  have hd' : d j ∈ vanish F l r n ∧ ‖d j‖ ≤ ‖x‖ := by
    unfold d
    split
    · exact ⟨hy,hn⟩
    exact ⟨(vanish F l r n).zero_mem,by simp⟩
  exact ⟨(vanish F l r n).add_mem (hc' j).1 hd'.1,
    (norm_add_le_max ..).trans (max_le ((hc' j).2.trans hz) hd'.2)⟩

theorem represents_X (hl : l < b) (y : Piece F l r) (hy : y ∈ vanish F l r n)
    (hn : ‖y‖ ≤ ‖variableX F l r * y‖) : Represents hl n (variableX F l r * y) := by
  classical
  let := finiteRoots hl
  refine ⟨fun i ↦ if i = none then y else 0,?_,?_⟩
  · simp [mul_ite,generator]
  intro i
  dsimp only
  split
  · exact ⟨hy,hn⟩
  exact ⟨(vanish F l r n).zero_mem,by simp⟩

end ScottishThirty.Deformation.Range
end
