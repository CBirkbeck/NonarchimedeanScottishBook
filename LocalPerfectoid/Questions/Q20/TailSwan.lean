module
public import LocalPerfectoid.Questions.Q20.ResidualSwan
public import LocalPerfectoid.Questions.Q20.TailFixed
public import LocalPerfectoid.Questions.Q20.GroupReduction
public import LocalPerfectoid.Questions.Q20.CompletionCriterion

/-! # A characteristic-p Swan criterion for a fixed integral finite group extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail
open TauCeti.Perfectoid Kummer Function

variable {p : ℕ} [hp : Fact p.Prime] {S T : Type} [CommRing S] [CommRing T]

theorem swan_of_roots (h : ∀ x : T, ∃ y, (p : T) ∣ x - y ^ p) :
    SwanSeminormal (Fibre p T) := by
  have := reduced p T
  apply reduced_swan (zero p)
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨y, hy⟩ := pi_roots h x
  refine ⟨red p y, ?_⟩
  rw [← map_pow]
  obtain ⟨w, hw⟩ := hy
  exact (congruent (fun n ↦ ⟨w n, congrFun hw n⟩)).symm

variable [Algebra S T]

theorem roots_of_swan (D : Data p S) [Algebra.IsIntegral (ℕ → S) (ℕ → T)]
    (h : SwanSeminormal (Fibre p T)) : ∀ x : Fibre p T, ∃ y, y ^ p = x := by
  have := reduced p T
  exact reduced_roots (zero p) (red p) Ideal.Quotient.mk_surjective (pi_roots D.surj) h

variable (G : Type) [Group G] [Finite G] [MulSemiringAction G T] [SMulCommClass G S T]
    [Algebra.IsInvariant S T G]

@[instance_reducible] def piAction : MulSemiringAction G (ℕ → T) :=
    { smul s z n := s • z n
      one_smul z := funext fun n ↦ one_smul G (z n)
      mul_smul s t z := funext fun n ↦ mul_smul s t (z n)
      smul_zero s := funext fun _ ↦ smul_zero s
      smul_add s x y := funext fun n ↦ smul_add s (x n) (y n)
      smul_one s := funext fun _ ↦ smul_one s
      smul_mul s x y := funext fun n ↦ smul_mul' s (x n) (y n) }

include G in
omit [Finite G] in
theorem product_action :
    let _act := piAction (T := T) G
    SMulCommClass G (ℕ → S) (ℕ → T) ∧ Algebra.IsInvariant (ℕ → S) (ℕ → T) G := by
  intro act
  have : Algebra.IsInvariant (ℕ → S) (ℕ → T) G := by
    constructor
    intro x hx
    choose y hy using fun n ↦ Algebra.IsInvariant.isInvariant (A := S) (G := G) (x n)
      (fun g ↦ congrFun (hx g) n)
    exact ⟨y, funext hy⟩
  exact ⟨inferInstance, this⟩

include G in
theorem integral_product : Algebra.IsIntegral (ℕ → S) (ℕ → T) := by
  let := piAction (T := T) G
  obtain ⟨_, _⟩ := product_action (S := S) (T := T) G
  exact Algebra.IsInvariant.isIntegral _ _ G

include G in
theorem uniform_iff (D : Data p S) {B : Type} [CommRing B] [Algebra T B]
    [IsIntegrallyClosedIn T B] (hB : IsUnit (p : B)) :
    (∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p) ↔ SwanSeminormal (Fibre p T) := by
  have := integral_product (S := S) (T := T) G
  exact ⟨swan_of_roots, fun h ↦ uniform D (algebraMap S T) hB (roots_of_swan D h)⟩

open TauCeti TauCeti.Huber
variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]

local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B

include G in
omit [Finite G] [Algebra.IsIntegral A B] [IsUniformAddGroup A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] in
theorem plus_action (hi : Injective (algebraMap A B)) :
    ∃ (_ : MulSemiringAction G (T₀)), SMulCommClass G (S₀) (T₀) ∧
      Algebra.IsInvariant (S₀) (T₀) G := by
  let v (s : G) := Tame.action (MulSemiringAction.toAlgHom A B s)
  have hv (s : G) (x : T₀) : (v s x).val = s • x.val := rfl
  let act : MulSemiringAction G (T₀) :=
    { smul s z := v s z
      one_smul z := Subtype.ext (one_smul G z.val)
      mul_smul s t z := Subtype.ext (mul_smul s t z.val)
      smul_zero s := map_zero (v s)
      smul_add s := map_add (v s)
      smul_one s := map_one (v s)
      smul_mul s := map_mul (v s) }
  have : Algebra.IsInvariant (S₀) (T₀) G := by
    constructor
    intro x hx
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) x.val
      (fun s ↦ (hv s x).symm.trans (congrArg Subtype.val (hx s)))
    have ha' : IsIntegral (S₀) a := IsIntegral.tower_bot hi (by rw [ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext ((congrArg (algebraMap A B) hc).trans ha)⟩
  exact ⟨act, ⟨fun g a z ↦ map_smul (v g) a z⟩, this⟩

include G in
/-- The uniform completion question for an integral finite group extension
is equivalent to preservation of the square-cube property in one reduced
characteristic-p quotient. -/
theorem completion_iff_swan (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B))
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ SwanSeminormal (Fibre p (T₀)) := by
  obtain ⟨_, _, _⟩ := plus_action G hi
  obtain ⟨D⟩ := data_of_integral p (S₀)
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  exact (completion_iff_mod_p w hw hu).trans (uniform_iff G D hB)

theorem symmetric_iff_swan (hu : IsUnit (p : A)) (w : S₀) (hw : IsPseudoUniformizer (w : A)) :
    (∀ (D : Type) [CommRing D] [Algebra A D] [Algebra.IsIntegral A D],
      SwanSeminormal D → PerfectoidCompletion D w p hw) ↔
    (∀ (n : ℕ) (D : Type) [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
      [MulSemiringAction (Equiv.Perm (Fin n)) D] [SMulCommClass (Equiv.Perm (Fin n)) A D]
      [Algebra.IsInvariant A D (Equiv.Perm (Fin n))],
      Injective (algebraMap A D) → SwanSeminormal D → SwanSeminormal (Fibre p (plus A D))) := by
  rw [Ordered.symmetric_iff]
  constructor
  · intro h n D _ _ _ _ _ _ hi hs
    exact (completion_iff_swan (Equiv.Perm (Fin n)) hu hi w hw).mp (h n D hi hs)
  · intro h n D _ _ _ _ _ _ hi hs
    exact (completion_iff_swan (Equiv.Perm (Fin n)) hu hi w hw).mpr (h n D hi hs)

end ScottishTwenty.Tail
end
