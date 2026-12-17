module
public import LocalPerfectoid.Questions.Q20.SwanGlue
import all LocalPerfectoid.Shared.SharpApproximation
import all LocalPerfectoid.Shared.ChangeBound
import Mathlib.Tactic.Ring

/-! # Arbitrarily accurate square-cube approximations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open LocalPerfectoid.ScottishBook.Step.Approximation
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open Filter Topology
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (π : PseudoUniformizerRoots p A)
local notation "O" => powerBoundedSubring A

theorem approximate_ratio (a : O) (b : A) (he : (a : A) ^ 3 = b ^ 2) (n : ℕ) :
    ∃ z : A, IsPowerBounded z ∧ IsPowerBounded ((z ^ 2 - a) * (↑(π.unitRoot 0 ^ n)⁻¹ : A)) ∧
      IsPowerBounded ((z ^ 3 - b) * (↑(π.unitRoot 0 ^ n)⁻¹ : A)) := by
  let e := π.unitRoot 0
  let d := e ^ n
  let k := (n + 1) * 2
  let f := fun i ↦ π.rootPB i ^ k
  have hf (i : ℕ) : f (i + 1) ^ p = f i := by
    unfold f; rw [pow_right_comm, π.rootPB_succ_pow]
  have h0 : (f 0 : A) = (↑((d * e) ^ 2) : A) := by
    unfold d e f k
    rw [Subring.coe_pow, π.coe_rootPB, ← pow_succ, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, π.coe_unitRoot, pow_mul]
  have h₀ : IsUnit (f 0 : A) := h0.symm ▸ ((d * e) ^ 2).isUnit
  obtain ⟨g₀, ⟨g, hg₀, hg⟩, c, hc, hag⟩ := approximate_integral a π k
  let u := (g 0 : A) * ↑((d * e) ^ 2)⁻¹
  have hu : u * (f 0 : A) = g 0 := by unfold u; rw [h0, mul_assoc, Units.inv_mul, mul_one]
  have ht : IsTopologicallyNilpotent (e : A) := by
    rw [show (e : A) =
      _ from π.coe_unitRoot 0]; exact π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent
  have close {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
      (ρ : A →+* R) (hρ : Continuous ρ) :
      Close (Units.map ρ.toMonoidHom e) (ρ (f 0)) (ρ (g 0)) (ρ a) := by
    apply Close.symm (hp := ht.map hρ)
    intro t h₁ h₂
    have h := controlled_of_mem hc ρ hρ t h₁ h₂
    have hh : ρ (a : A) - ρ (g 0) = ρ (e : A) * ρ (c : A) := by
      rw [hag, hg₀, Subring.coe_add, Subring.coe_mul, π.coe_rootPB, map_add, map_mul,
        add_sub_cancel_left, show (e : A) = _ from π.coe_unitRoot 0]
    let E := Units.map ρ.toMonoidHom e
    rw [hh]
    change IsPowerBounded ((E : R) * ρ c * ↑t⁻¹ * ↑E⁻¹)
    rw [mul_assoc (E : R), mul_comm (E : R), mul_assoc, Units.mul_inv, mul_one]
    exact h
  let w := π.rootPB 2
  have hw : IsPseudoUniformizer (w : A) := by
    rw [show (w : A) = _ from π.coe_rootPB 2]; exact π.isPseudoUniformizer_root 2
  have h4 : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
  have hw0 : w ^ (p ^ 2) = π.rootPB 0 := π.rootPB_pow 2
  have hd : (w ^ 2) ^ p ∣ (p : O) :=
    (pow_dvd_pow_of_dvd ((pow_dvd_pow _ (show 2 ≤ p ^ 2 by omega)).trans (dvd_of_eq hw0)) p).trans
      (π.rootPB_pow_dvd 0)
  obtain ⟨B, C, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l, r, s,
    t, H, hl, ⟨v, hv, hb⟩, hs⟩ :=
    exists_cut u f g h₀ hu hf hg w hw hd
  have hpb := IsPowerBounded.of_isTopologicallyNilpotent ht
  refine glue H _ _ (mem_powerBoundedSubring.mp a.property) he d e (hpb.pow _) hpb ?_ ?_ ?_
  · have h := (close l H.cl).bound (ht.map H.cl) (Units.map l.toMonoidHom ((d * e) ^ 2))
      (show IsPowerBounded (l (g 0 : A) * l (↑((d * e) ^ 2)⁻¹ : A)) by rw [← map_mul]; exact hl)
      (by rw [h0]; change IsPowerBounded (l _ * l (↑((d * e) ^ 2)⁻¹ : A)); rw
            [← map_mul, Units.mul_inv, map_one]; exact isPowerBounded_one)
    change IsPowerBounded (l (a : A) * l (↑((d * e) ^ 2)⁻¹ : A)) at h
    rwa [← map_mul, ← inv_pow, Units.val_pow_eq_pow_val] at h
  · have hi : IsUnit (r (g 0 : A)) := by
      rw [← hu, map_mul]; exact (IsUnit.of_mul_eq_one _ hv).mul (h₀.map _)
    have hh : r (f 0 : A) * ↑hi.unit⁻¹ = v := by
      apply hi.mul_left_cancel
      rw [mul_left_comm, hi.mul_val_inv, mul_one, ← hu, map_mul, mul_comm (r u), mul_assoc, hv,
        mul_one]
    exact ((close r H.cr).unit (ht.map H.cr) hi (hh.symm ▸ hb)).choose
  · intro z hz
    obtain ⟨y, hy⟩ := (pow_dvd_pow w (show 3 ≤ p ^ 2 by omega)).trans (dvd_of_eq hw0)
    have hz' := hs _ (((mem_powerBoundedSubring.mp y.property).map_of_isTateRing
      H.cl.continuousAt).map_of_isTateRing H.cp.continuousAt |>.mul hz)
    rw [show (e : A) = (π.rootPB 0 : A) from (π.coe_unitRoot 0).trans (π.coe_rootPB 0).symm,
      hy, Subring.coe_mul, Subring.coe_pow, map_mul, map_mul, map_pow, map_pow, mul_assoc]
    exact hz'

end ScottishTwenty.Laurent
end
