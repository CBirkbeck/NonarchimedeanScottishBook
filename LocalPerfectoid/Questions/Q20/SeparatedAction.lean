module
public import LocalPerfectoid.Questions.Q20.Selector
public import LocalPerfectoid.Questions.Q20.Solvable

/-! # Nonsolvable groups with a separated quotient over a ramified solvable subgroup -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Kummer

variable {A B G : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

/-- This hypothesis involves only ordinary ideals of the integral lattice. -/
def Test (p : ℕ) (G A B : Type) [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] : Prop :=
  ∃ d : plus A B, ((d ^ (Fintype.card G - 1)) ^ p)^2 ∣ (p : plus A B) ∧
    ∀ g : G, g ≠ 1 → d ∈ Ideal.span (Set.range (fun x : plus A B ↦
      x - Tame.action (MulSemiringAction.toAlgHom A B g) x))

/-- The integral lattice need not be finite over the base lattice. -/
theorem perfectoid (hu : IsUnit (p:A)) (hi : Injective (algebraMap A B))
    (h : Test p G A B) (w : S) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  let v (s : G) := Tame.action (MulSemiringAction.toAlgHom A B s)
  have hv (s : G) (x : T) : (v s x).val = s • x.val := rfl
  let act : MulSemiringAction G (T) :=
    { smul s z := v s z
      one_smul z := Subtype.ext (one_smul G z.val)
      mul_smul s t z := Subtype.ext (mul_smul s t z.val)
      smul_zero s := map_zero (v s)
      smul_add s := map_add (v s)
      smul_one s := map_one (v s)
      smul_mul s := map_mul (v s) }
  have : Algebra.IsInvariant (S) (T) G := by
    constructor
    intro x hx
    obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) x.val
      (fun s ↦ (hv s x).symm.trans (congrArg Subtype.val (hx s)))
    have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [ha];exact x.property)
    obtain ⟨c,hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c,Subtype.ext ((congrArg (algebraMap A B) hc).trans ha)⟩
  obtain ⟨D⟩ := data_of_integral p (S)
  have hB : IsUnit (p:B) := by rw [← map_natCast (algebraMap A B)];exact hu.map _
  exact (completion_iff_mod_p w hw hu).mpr (Separated.roots (G := G) D hB (show Separated p G (T) from h))

open Solvable

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The unknown action above a solvable normal subgroup need only satisfy
the one-scale test on the intermediate ring. No free-action condition is
imposed on the subgroup. -/
theorem solvable_kernel (H : Subgroup G) [H.Normal] [Group.IsSolvable H]
    [Fintype (G ⧸ H)] (hu : IsUnit (p:A)) (hi : Injective (algebraMap A B))
    (hs : SwanSeminormal B) (h : Test p (G ⧸ H) A (FixedPoints.subalgebra A B H))
    (w : S) (hw : IsPseudoUniformizer (w:A)) : PerfectoidCompletion B w p hw := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have hb := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis hb
  have : IsUniform B := uniform hb
  have : IsReduced (Completion B) := IsUniform.isReduced
  obtain ⟨a,act,hc,hcomm,hInv,he,hej,heq⟩ := completed hw hb hi
    (unit_nat hu (Fintype.card_pos (α := G)))
  let f : B →ₐ[A] Completion B :=
    { Completion.coeRingHom with commutes' := fun a ↦ (hej a).symm }
  have hfix : PerfectoidCompletion (FixedPoints.subalgebra A B H) w p hw :=
    Separation.perfectoid hu (fun _ _ e ↦ hi (congrArg Subtype.val e)) h w hw
  exact reduce_completed H (D := Completion B) (G := G) (A := A) (B := B)
    (p := p) (unit_nat hu Nat.card_pos) hi hs hw hb f (Completion.isUniformInducing_coe _)
    Completion.denseRange_coe he heq hfix (solved p H)

end ScottishTwenty.Separation
end
