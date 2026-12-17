module
public import LocalPerfectoid.Questions.Q25.VaryingOpen
public import LocalPerfectoid.Questions.Q25.PathCover

/-! # Affinoid path charts from towers of inverse images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology Filter UniformSpace
open Rigid

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)
    (hS : ∀ i, IsSheafyForEveryPresentation (S i).plus)
    (P : ∀ i, PairOfDefinition (A i)) (hP : ∀ i, (P i).ringOfDefinition ≤ (S i).plus)

open CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local
variable {X : PreAdicSpace.{0}} (F : X ⟶ X)
    (j : ∀ i, (aff (S i) (P i) (hP i) ⟶ X)) (hj : ∀ i, IsOpenImmersion (j i))
    (ht : ∀ n, j (n + 1) ≫ F =
      presentationLimitPreAdicSpacePairComap (P n) (P (n + 1)) (hP n) (hP (n + 1))
        ((hS (n + 1)).isSheaf (P (n + 1)) (hP (n + 1))) (transitionHom S σ hc hp n (n + 1)
          (Nat.le_succ _)) ≫ j n)
    (hr : ∀ n (x : X), F.base x ∈ Set.range (j n).base → x ∈ Set.range (j (n + 1)).base)

local notation "B" => Limit S σ hc hp hπ
local notation "R" => limitPair S σ hc hp hπ

include hj ht hr

/-- For every sheafy presentation of the completed tower, its actual
structural sheaf admits dense sections pulled back from finite stages. -/
theorem chart (hR : IsSheafyForEveryPresentation (R).plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ (R).plus) :
    ∃ (L : ℕ → (aff R Q hQ ⟶ X)) (u : aff R Q hQ → Paths F.base),
      (∀ n, L (n + 1) ≫ F = L n) ∧ IsOpenEmbedding u ∧ (∀ x n, (u x).val n = (L n).base x) ∧
      Dense (⋃ n, imageSections (L n)) ∧ Set.range u = {x | x.val 0 ∈ Set.range (j 0).base} := by
  let l (n : ℕ) := presentationLimitPreAdicSpacePairComap (P n) Q (hP n) hQ
    (hR.isSheaf Q hQ) (stageHom S σ hc hp hπ n)
  let J : ∀ i, spa (S i).plus → X := fun i ↦ (j i).base
  have hJ (i) : IsOpenEmbedding (J i) := (j i).isOpenEmbedding
  have he (n y) : F.base (J (n + 1) y) = J n
      ((transitionHom S σ hc hp n (n + 1) (Nat.le_succ _)).spaComap y) := by
    apply (congrArg (fun f ↦ f.base y) (ht n)).trans
    exact congrArg (J n) (presentationLimitPreAdicSpacePairComap_base_apply (P n) (P (n + 1))
      (hP n) (hP (n + 1)) ((hS (n + 1)).isSheaf _ (hP (n + 1)))
      (transitionHom S σ hc hp n (n + 1) (Nat.le_succ _)) y)
  obtain ⟨u, hu, he', hur⟩ := open_paths S σ hc hp hπ F.base J hJ he hr
  refine ⟨fun n ↦ l n ≫ j n, u, ?_, hu, ?_, ?_, hur⟩
  · intro n
    unfold l
    rw [Category.assoc, ht, ← Category.assoc, ← presentationLimitPreAdicSpacePairComap_comp,
      stage_comp]
  · intro x n
    exact (he' x n).trans (congrArg (J n) (presentationLimitPreAdicSpacePairComap_base_apply
      (P n) Q (hP n) hQ (hR.isSheaf Q hQ) (stageHom S σ hc hp hπ n) x).symm)
  · let I := presentationLimitPreAdicSpaceTopIso Q (R).plus
      (R).isRingOfIntegralElements.isPowerBounded_of_mem hQ
    intro x
    have hx : I.inv.val (I.hom.val x) = x :=
      presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
    rw [← hx]
    apply closure_minimal _ (isClosed_closure.preimage I.inv.property) ((dense S σ hc hp hπ) _)
    intro y hy
    obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.mp hy
    apply subset_closure
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change (I.inv.val.comp (stageHom S σ hc hp hπ n).toRingHom) a ∈ _
    have h := presentationLimitAppTop_pairComap (P n) Q (S n) R (hP n) hQ (hR.isSheaf Q hQ)
      (stageHom S σ hc hp hπ n)
    rw [← h, presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply]
    exact imageSections_of_open (l n) (j n) _

/-- A perfectoid completed tower supplies a sheafy open path chart. -/
theorem adic_chart (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p B] :
    IsSheafyForEveryPresentation (R).plus ∧
    ∃ (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ (R).plus)
      (L : ℕ → (aff R Q hQ ⟶ X)) (u : aff R Q hQ → Paths F.base),
      (∀ n, L (n + 1) ≫ F = L n) ∧ IsOpenEmbedding u ∧ (∀ x n, (u x).val n = (L n).base x) ∧
      Dense (⋃ n, imageSections (L n)) ∧ Set.range u = {x | x.val 0 ∈ Set.range (j 0).base} := by
  have : IsStablyUniform B := LocalPerfectoid.ScottishBook.Step.stable p B
  have hR := isSheafyForEveryPresentation_of_isStablyUniform (R).isRingOfIntegralElements
  obtain ⟨Q, hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le (R).isRingOfIntegralElements.isOpen
  exact ⟨hR, Q, hQ, chart S σ hc hp hπ hS P hP F j hj ht hr hR Q hQ⟩

end ScottishTwentyFive.Eventual.Varying
end
