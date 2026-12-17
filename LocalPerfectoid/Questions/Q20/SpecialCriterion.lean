module
public import LocalPerfectoid.Questions.Q20.ModSwan
public import TauCeti.RingTheory.Perfectoid.Integral.Pi

/-! # Reduction of finite-group Frobenius to Swan seminormality modulo the radical of p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail
open TauCeti TauCeti.Perfectoid TauCeti.Huber Kummer Function

variable {p : ℕ} [hp : Fact p.Prime] {S T B : Type}
    [CommRing S] [CommRing T] [CommRing B] [Algebra S T] [Algebra T B]

private theorem pi_closed [IsIntegrallyClosedIn T B] :
    IsIntegrallyClosedIn (ℕ → T) (ℕ → B) := by
  refine isIntegrallyClosedIn_iff.mpr ⟨fun x y h ↦ funext fun n ↦
    (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
      (show algebraMap T B (x n) = algebraMap T B (y n) from congrFun h n), ?_⟩
  intro x hx
  have hint (n : ℕ) : IsIntegral T (x n) := by
    apply RingHom.IsIntegralElem.of_comp (f := Pi.evalRingHom (fun _ : ℕ ↦ T) n)
      (g := algebraMap T B)
    exact RingHom.IsIntegralElem.map hx (Pi.evalRingHom (fun _ : ℕ ↦ B) n)
  choose y hy using fun n ↦ IsIntegrallyClosedIn.algebraMap_eq_of_integral (hint n)
  exact ⟨y, funext hy⟩

private theorem pi_swan (h : SwanSeminormal T) : SwanSeminormal (ℕ → T) := by
  intro x y he
  choose z hz hz' using fun n ↦ h (x n) (y n) (congrFun he n)
  exact ⟨z, funext hz, funext hz'⟩

/-- The remaining purely algebraic assertion about the ordinary reduced special fibre.
The auxiliary ring witnesses integral closedness after inverting p. -/
def SpecialCase (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Prop :=
  ∀ (S T B : Type) [CommRing S] [CommRing T] [CommRing B] [Algebra S T] [Algebra T B]
    [IsIntegralPerfectoid p S] [IsIntegrallyClosedIn T B] [MulSemiringAction G T]
    [SMulCommClass G S T] [Algebra.IsInvariant S T G],
    Injective (algebraMap S T) → IsUnit (p : B) → SwanSeminormal T → SwanSeminormal (Special p T)

variable {G : Type} [Group G] [Finite G] [MulSemiringAction G T] [SMulCommClass G S T]
    [Algebra.IsInvariant S T G]

/-- No uniformity in the exponent in the reduced quotient has to be assumed. -/
theorem SpecialCase.roots (h : SpecialCase p G) [IsIntegralPerfectoid p S]
    [IsIntegrallyClosedIn T B] (hi : Injective (algebraMap S T)) (hB : IsUnit (p : B))
    (hs : SwanSeminormal T) : ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  let act := piAction (T := T) G
  obtain ⟨hsm, hinv⟩ := product_action (S := S) (T := T) G
  have : IsIntegrallyClosedIn (ℕ → T) (ℕ → B) := pi_closed
  have : Algebra.IsIntegral (ℕ → S) (ℕ → T) := Algebra.IsInvariant.isIntegral _ _ G
  have hi' : Injective (algebraMap (ℕ → S) (ℕ → T)) :=
    fun x y he ↦ funext fun n ↦ hi (show algebraMap S T (x n) = algebraMap S T
    (y n) from congrFun he n)
  have hB' : IsUnit (p : ℕ → B) := by
    rw [← map_natCast (Pi.constRingHom ℕ B)]
    exact hB.map _
  obtain ⟨D⟩ := data_of_integral p S
  exact (special_product_iff D hB).mp (h _ _ _ hi' hB' (pi_swan hs))

/-- In the integral formulation, the universal reduced test is equivalent
to the full Frobenius assertion for the same finite group. -/
theorem specialCase_iff :
    SpecialCase p G ↔
    ∀ (S T B : Type) [CommRing S] [CommRing T] [CommRing B] [Algebra S T] [Algebra T B]
      [IsIntegralPerfectoid p S] [IsIntegrallyClosedIn T B] [MulSemiringAction G T]
      [SMulCommClass G S T] [Algebra.IsInvariant S T G],
      Injective (algebraMap S T) → IsUnit (p : B) → SwanSeminormal T →
        ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  constructor
  · intro h S T B _ _ _ _ _ _ _ _ _ _ hi hB hs
    exact h.roots hi hB hs
  · intro h S T B _ _ _ _ _ _ _ _ _ _ hi hB hs
    have := Algebra.IsInvariant.isIntegral S T G
    obtain ⟨D⟩ := data_of_integral p S
    apply (special_iff D.surj).mpr
    intro x
    obtain ⟨y, hy⟩ := h S T B hi hB hs x
    exact ⟨y, 1, by rwa [pow_one]⟩

variable {A C : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing C] [Algebra A C] [Algebra.IsIntegral A C]
local notation "S₀" => powerBoundedSubring A

theorem SpecialCase.groupCase (h : SpecialCase p G) (hu : IsUnit (p : A))
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : Ordered.groupCase p w hw G := by
  intro C _ _ _ _ _ _ hi hs
  obtain ⟨act, hsm, hinv⟩ := plus_action G hi
  have hi' : Injective (algebraMap (S₀) (plus A C)) :=
    fun _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he))
  have hB : IsUnit (p : C) := by rw [← map_natCast (algebraMap A C)]; exact hu.map _
  exact (completion_iff_mod_p w hw hu).mpr (h.roots hi' hB (Tame.swan_plus hs))

theorem reduction (h : ∀ n : ℕ, SpecialCase p (Equiv.Perm (Fin n)))
    (hu : IsUnit (p : A)) (hs : SwanSeminormal C)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion C w p hw :=
  Ordered.reduction (fun n ↦ (h n).groupCase hu w hw) hs

end ScottishTwenty.Tail
end
