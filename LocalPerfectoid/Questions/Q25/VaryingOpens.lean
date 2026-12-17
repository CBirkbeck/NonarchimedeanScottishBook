module
public import LocalPerfectoid.Questions.Q25.VaryingChart

/-! # Transition homomorphisms from inclusions of affinoid opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology Filter UniformSpace
open Rigid

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (hS : ∀ i, IsSheafyForEveryPresentation (S i).plus)
    (P : ∀ i, PairOfDefinition (A i)) (hP : ∀ i, (P i).ringOfDefinition ≤ (S i).plus)

open CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

namespace OpensTower

variable (f : ∀ n, (S n).Hom (S (n + 1)))

def chain (i k : ℕ) (h : i ≤ k) : (S i).Hom (S k) :=
  Nat.leRec (motive := fun m _ ↦ (S i).Hom (S m)) (Pair.Hom.id _)
    (fun {m} _ u ↦ (f m).comp u) h

theorem chain_id (i : ℕ) : chain S f i i le_rfl = Pair.Hom.id _ := Nat.leRec_self _ _

theorem chain_succ {i k : ℕ} (h : i ≤ k) :
    chain S f i (k + 1) (Nat.le_succ_of_le h) = (f k).comp (chain S f i k h) :=
  Nat.leRec_succ _ _ h

theorem chain_step (i : ℕ) : chain S f i (i + 1) (Nat.le_succ _) = f i := by
  rw [chain_succ S f (le_refl _), chain_id]
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.comp_id]

theorem chain_comp {i l k : ℕ} (h : i ≤ l) (h' : l ≤ k) :
    chain S f i k (h.trans h') = (chain S f l k h').comp (chain S f i l h) := by
  induction h' with
  | refl =>
    rw [chain_id]
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.id_comp]
  | step he ih =>
    rw [chain_succ S f (h.trans he), ih, chain_succ S f he]
    apply Pair.Hom.ext
    simp only [Pair.Hom.toRingHom_comp, RingHom.comp_assoc]

def σ (i k : ℕ) (h : i ≤ k) : A i →+* A k :=
  (chain S f i k h).toRingHom

instance system : DirectedSystem A (σ S f · · ·) where
  map_self i x := by
    unfold σ
    rw [chain_id, Pair.Hom.toRingHom_id]
    rfl
  map_map i j k h h' x := by
    unfold σ
    rw [chain_comp S f h h', Pair.Hom.toRingHom_comp]
    rfl

theorem cont (i k : ℕ) (h : i ≤ k) : Continuous (σ S f i k h) :=
  (chain S f i k h).continuous_toRingHom

theorem plus (i k : ℕ) (h : i ≤ k) (a : A i) (ha : a ∈ (S i).plus) :
    σ S f i k h a ∈ (S k).plus :=
  (chain S f i k h).map_mem_plus a ha

theorem transition_step (n : ℕ) :
    transitionHom S (σ S f) (cont S f) (plus S f) n (n + 1) (Nat.le_succ n) = f n := by
  apply Pair.Hom.ext
  change (chain S f n (n + 1) _).toRingHom = _
  rw [chain_step]

variable [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]

variable {X : PreAdicSpace.{0}} (F : X ⟶ X)
    (j : ∀ i, (aff (S i) (P i) (hP i) ⟶ X)) (hj : ∀ i, IsOpenImmersion (j i))
    (ht : ∀ n, Set.range (j (n + 1) ≫ F).base ⊆ Set.range (j n).base)

/-- Pullback of functions on the successive members of an inverse-image
tower. The factorization uses only one inclusion of the open subsets. -/
def step (n : ℕ) : (S n).Hom (S (n + 1)) :=
  letI := hj n
  presentationLimitHomPairHom (P n) (P (n + 1)) (S n) (S (n + 1)) (hP n) (hP (n + 1))
    (IsOpenImmersion.lift (j n) (j (n + 1) ≫ F) (ht n))

local notation "φ" => step S P hP F j hj ht

theorem factor (n : ℕ) : j (n + 1) ≫ F =
    presentationLimitPreAdicSpacePairComap (P n) (P (n + 1)) (hP n) (hP (n + 1))
      ((hS (n + 1)).isSheaf (P (n + 1)) (hP (n + 1)))
      (transitionHom S (σ S φ) (cont S φ) (plus S φ) n (n + 1) (Nat.le_succ n)) ≫ j n := by
  rw [transition_step]
  unfold step
  rw [presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom]
  exact (IsOpenImmersion.lift_fac _ _ _).symm

end OpensTower
end ScottishTwentyFive.Eventual.Varying
end
