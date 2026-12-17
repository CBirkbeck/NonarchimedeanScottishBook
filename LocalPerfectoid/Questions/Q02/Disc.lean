module

public import LocalPerfectoid.Questions.Q02.Coordinates

/-!
# The disc and common circle for the signed example

The restriction map, denominator clearing, roots, and projection away
from the disc are computed for the concrete completed charts.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric

open LocalPerfectoid.Sparse Carry TauCeti.Perfectoid TauCeti.Huber
variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    (e : GaussMap K M F) (p : ℕ)

theorem chart_mono {S T : AddSubmonoid M} (h : S ≤ T) : chart e S ≤ chart e T := by
  apply Subring.topologicalClosure_mono
  intro y hy
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hy
  exact Subring.mem_map.mpr ⟨f, fun i hi ↦ h (hf i hi), rfl⟩

abbrev B := chart e (disc p)
abbrev D := chart e (circle p)
abbrev uB := monomial e (disc p) ⟨U, U_mem p⟩
abbrev z := monomial e (circle p)

def restrict : letI := alg e (disc p); letI := alg e (circle p)
    B e p →ₐ[K] D e p :=
  letI := alg e (disc p)
  letI := alg e (circle p)
  { Subring.inclusion (chart_mono e (disc_le_circle p)) with commutes' := fun _ ↦ rfl }

theorem restrict_norm (x : B e p) : ‖restrict e p x‖ = ‖x‖ := rfl

theorem clear_monomial (i : circle p) :
    ∃ (n : ℕ) (x : B e p), restrict e p x = z e p i * restrict e p (uB e p) ^ n := by
  obtain ⟨n, hn⟩ := clear i.property
  refine ⟨n, monomial e _ ⟨_, hn⟩, Subtype.ext ?_⟩
  change e.X (i.val + n • U) = e.X i.val * ((uB e p : F) ^ n)
  rw [e.X_add]
  exact congrArg (fun t ↦ e.X i.val * t)
    (monomial_pow e (disc p) ⟨U, U_mem p⟩ n).symm

/-- The obstruction is located at u⁻¹v³. -/
def special : circle p :=
  ⟨(-1, 3, 0), (grid_one p).neg, by simpa using InGrid.of_nat p 3,
    by norm_num, fun _ ↦ grid_zero p⟩

variable [Fact p.Prime]
def target : circle p := ⟨root p (root p (special p).val),
  root_circle (root_circle (special p).property)⟩

theorem target_neg : (target p).val.1 < 0 := by
  have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos neg_one_lt_zero hp) hp

theorem target_power : (z e p (target p) ^ p) ^ p = z e p (special p) := by
  apply Subtype.ext
  rw [z, ← pow_mul, monomial_pow, mul_smul]
  exact congrArg e.X ((congrArg (p • ·) (root_pow p _)).trans (root_pow p _))

section Project
variable [CompleteSpace K]

theorem disc_projection (j : disc p) :
    read e (circle p) (target p).val (restrict e p (monomial e (disc p) j)) = 0 := by
  let i : circle p := ⟨j.val, disc_le_circle p j.property⟩
  change read e (circle p) (target p).val (monomial e (circle p) i) = 0
  rw [read_monomial, ite_eq_right]
  intro h
  exact (target_neg p).not_ge (h ▸ show 0 ≤ i.val.1 from j.property.2)

/-- Even the completed disc maps to zero under the test functional. -/
theorem disc_projection_all [IsUltrametricDist F] (x : B e p) :
    read e (circle p) (target p).val (restrict e p x) = 0 := by
  let := alg e (circle p)
  let := alg e (disc p)
  let P := read e (circle p) (target p).val
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, a, -, he⟩ := family e (disc p) x ε hε
  have hz : P (restrict e p (∑ j ∈ s, a j • monomial e (disc p) j)) = 0 := by
    rw [map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, map_smul]
    exact (congrArg (a j • ·) (disc_projection e p j)).trans (smul_zero _)
  have h := read_le e (circle p) (target p).val (restrict e p
    (x - ∑ j ∈ s, a j • monomial e (disc p) j))
  rw [restrict_norm] at h
  rw [zero_add]
  apply le_trans _ (h.trans he)
  change ‖P _‖ ≤ ‖P _‖
  rw [map_sub, map_sub, hz, sub_zero]

theorem projection_target (a : K) :
    letI := alg e (circle p)
    ‖read e (circle p) (target p).val (a • z e p (target p))‖ = ‖a • z e p (target p)‖ := by
  let := alg e (circle p)
  rw [map_smul, norm_smul, norm_smul, z, read_monomial, ite_eq_left rfl, norm_one, monomial_norm]

end Project

variable [IsAlgClosed K] [CharZero K] [IsUltrametricDist F]
    [CompleteSpace F]

theorem chart_perfectoid (hs : ‖(p : K)‖ < 1) (S : AddSubmonoid M)
    (hr : ∀ m ∈ S, root p m ∈ S) :
    letI := alg e S
    letI := complete e S
    letI := IsTateRing.of_normedAlgebra K (chart e S)
    IsPerfectoidTateRing p (chart e S) := by
  let := alg e S
  let := complete e S
  let := IsTateRing.of_normedAlgebra K (chart e S)
  exact (family e S).perfectoid (fun x _ _ ↦ norm_pow x _)
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hs
    (fun i ↦ (monomial_norm e S i).le) (has_roots e S p hr)

theorem disc_perfectoid (hs : ‖(p : K)‖ < 1) :
    letI := alg e (disc p)
    letI := complete e (disc p)
    letI := IsTateRing.of_normedAlgebra K (B e p)
    IsPerfectoidTateRing p (B e p) := chart_perfectoid e p hs _ (fun _ ↦ root_disc)

theorem circle_perfectoid (hs : ‖(p : K)‖ < 1) :
    letI := alg e (circle p)
    letI := complete e (circle p)
    letI := IsTateRing.of_normedAlgebra K (D e p)
    IsPerfectoidTateRing p (D e p) := chart_perfectoid e p hs _ (fun _ ↦ root_circle)

end ScottishBook.Question02.Toric
end
end
