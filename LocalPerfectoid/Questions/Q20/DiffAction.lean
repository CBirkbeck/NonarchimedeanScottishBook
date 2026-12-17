module
public import LocalPerfectoid.Questions.Q20.DiffInduction
public import LocalPerfectoid.Questions.Q20.SeparatedAction

/-! # Tame finite group actions and fixed-point ideals -/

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

/-- Every fixed-point ideal on the lattice is generated, modulo p,
by the p-th powers of its defining differences. -/
def DifferenceTest (p : ℕ) (G A B : Type) [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] [SMulCommClass G A B] : Prop :=
  ∀ g : G, let u := fun x : plus A B ↦ x - Tame.action (MulSemiringAction.toAlgHom A B g) x
           Ideal.span (Set.range u) ≤ Ideal.span (insert (p : plus A B) (Set.range fun x ↦ u x ^ p))

omit [Algebra.IsIntegral A B] in
theorem integral_iff (hi : Injective (algebraMap A B)) (hc : (Fintype.card G).Coprime p) :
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
  obtain ⟨D⟩ := data_of_integral p (S)
  have hn : IsUnit (Fintype.card G : T) := by
    rw [← map_natCast (algebraMap (S) (T))]
    exact (Tame.unit_order Fintype.card_pos hc).map _
  exact roots_iff (G := G) D hn

theorem perfectoid_of_differences (hi : Injective (algebraMap A B))
    (hc : (Fintype.card G).Coprime p) (h : DifferenceTest p G A B)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  apply completion_of_surjective B w hw v hv hd
  intro x
  obtain ⟨y, hy⟩ := (integral_iff hi hc).mpr h x
  refine ⟨y, dvd_trans ?_ hy⟩
  simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S) (T)) hd

theorem perfectoid_iff_differences (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B))
    (hc : (Fintype.card G).Coprime p) (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ DifferenceTest p G A B :=
  (completion_iff_mod_p w hw hu).trans (integral_iff hi hc)

end ScottishTwenty.Separation
end
