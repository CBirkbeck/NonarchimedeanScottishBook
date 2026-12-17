module
public import LocalPerfectoid.Questions.Q20.WildInduction

/-! # The fixed-point ideal criterion for arbitrary finite group actions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {A B G : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

omit [Algebra.IsIntegral A B] in
theorem wild_integral_iff (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B)) :
    (∀ x : T, ∃ y, (p : T) ∣ x - y ^ p) ↔ DifferenceTest p G A B := by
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
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) x.val
      (fun s ↦ (hv s x).symm.trans (congrArg Subtype.val (hx s)))
    have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext ((congrArg (algebraMap A B) hc).trans ha)⟩
  have : SMulCommClass G (S) (T) := ⟨fun g a z ↦ map_smul (v g) a z⟩
  obtain ⟨D⟩ := data_of_integral p (S)
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  exact (show (∀ x : T, Good p (p : T) x) ↔ Saturated p G (T) from
    ⟨saturated_of_roots, Wild.roots hB D⟩)

/-- The same test for all finite group actions in mixed characteristic. -/
theorem perfectoid_iff_fixed_ideals (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B))
    (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ DifferenceTest p G A B :=
  (completion_iff_mod_p w hw hu).trans (wild_integral_iff hu hi)

end ScottishTwenty.Separation
end
