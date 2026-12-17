module
public import LocalPerfectoid.Questions.Q21.GaussLimit
public import LocalPerfectoid.Questions.Q21.TwentyOneFullPlus
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.FiniteAlgebra

/-! # Surjectivity of the projections of a countable tower -/
@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Tilde

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

private theorem extend_point {X : ℕ → Type} (r : ∀ i j, i ≤ j → X j → X i)
    (hid : ∀ i x, r i i le_rfl x = x)
    (hc : ∀ i j k h h' x, r i j h (r j k h' x) = r i k (h.trans h') x)
    (hs : ∀ i, Function.Surjective (r i (i + 1) (Nat.le_succ i)))
    (n : ℕ) (x : X n) :
    ∃ w : ∀ i, X i, w n = x ∧ ∀ i j h, r i j h (w j) = w i := by
  choose lift hlift using hs
  let y : ∀ j, n ≤ j → X j := fun _ h ↦
    Nat.leRec (motive := fun i _ ↦ X i) x (fun {k} _ ↦ lift k) h
  let w : ∀ j, X j := fun j ↦ if h : n ≤ j then y j h else r j n (le_of_not_ge h) x
  have hw : w n = x := by simp [w, y]
  have step (j) : r j (j + 1) (Nat.le_succ j) (w (j + 1)) = w j := by
    rcases (show n ≤ j ∨ n = j + 1 ∨ j + 1 < n by omega) with h | h | h
    · rw [show w (j + 1) = lift j (w j) by
        simp only [w, dite_eq_left h, dite_eq_left (h.trans (Nat.le_succ j)), y,
          Nat.leRec_succ _ _ h]]
      exact hlift j _
    · subst n
      rw [hw]
      simp only [w, dite_eq_right (Nat.not_succ_le_self j)]
    · simp only [w, dite_eq_right (not_le_of_gt h), dite_eq_right
        (not_le_of_gt ((Nat.lt_succ_self _).trans h)), hc]
  refine ⟨w, hw, ?_⟩
  intro i j h
  induction h with
  | refl => exact hid _ _
  | @step j h ih => rw [← hc i j _ h (Nat.le_succ j), step, ih]

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    {D : ℕ → Type} [∀ i, CommRing (D i)]
    [∀ i, TopologicalSpace (D i)] [∀ i, IsTopologicalRing (D i)] [∀ i, IsTateRing (D i)]
    (t : ∀ i j, i ≤ j → D i →+* D j) (ht : ∀ i j h, Continuous (t i j h))
    (ι : ∀ i, D i →+* R) (hi : ∀ i, IsEmbedding (ι i))

theorem projection_surjective (hcomp : ∀ i j (h : i ≤ j), (ι j).comp (t i j h) = ι i)
    (hlim : ∃ e : Space R ≃ₜ Compatible t ht, ∀ x i, (e x).val i = pull (ι i) (hi i).continuous x)
    (hs : ∀ i, Function.Surjective (pull (t i (i + 1) (Nat.le_succ i)) (ht _ _ _))) (n : ℕ) :
    Function.Surjective (pull (ι n) (hi n).continuous) := by
  intro x
  let r := fun i j h ↦ pull (t i j h) (ht i j h)
  have hid : ∀ i a, r i i le_rfl a = a := by
    intro i a
    have he : t i i le_rfl = RingHom.id _ := RingHom.ext fun b ↦
      (hi i).injective (DFunLike.congr_fun (hcomp i i le_rfl) b)
    apply Subtype.ext
    unfold r
    rw [pull, spaComap_val, he, comap_id, id]
  have hc : ∀ i j k h h' a, r i j h (r j k h' a) = r i k (h.trans h') a := by
    intro i j k h h' a
    have he : (t j k h').comp (t i j h) = t i k (h.trans h') := by
      apply RingHom.ext
      intro b
      apply (hi k).injective
      change ((ι k).comp ((t j k h').comp (t i j h))) b = ((ι k).comp _) b
      rw [← RingHom.comp_assoc, hcomp, hcomp, hcomp]
    apply Subtype.ext
    unfold r
    rw [pull, pull, pull, spaComap_val, spaComap_val, spaComap_val, comap_comap, he]
  obtain ⟨w, hw, h⟩ := extend_point r hid hc hs n x
  obtain ⟨e, he⟩ := hlim
  obtain ⟨z, hz⟩ := e.surjective ⟨w, h⟩
  exact ⟨z, by rw [← he, hz]; exact hw⟩

end ScottishTwentyOne.Tilde

namespace ScottishTwentyOne.Gauss

open ScottishTwentyOne.Tilde TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] [CharP K p]

theorem step_surjective (s : K) (hs : IsUnit s) (he : c = s ^ p) (i : ℕ) :
    Function.Surjective (pull (incl p c i (i + 1) (Nat.le_succ i))
      (incl_continuous p c _ _ _)) := by
  obtain ⟨φ, e, hφ⟩ := full_pairs p c i s hs he
  have hff : φ.toRingHom.FaithfullyFlat := by
    rw [e]
    let := (incl p c i (i + 1) (Nat.le_succ i)).toAlgebra
    obtain ⟨_, _, _⟩ := incl_etale p c i _ (Nat.le_succ i) (level_etale p c i s hs he)
    exact (inferInstance : Module.FaithfullyFlat (D p c i) (D p c (i + 1)))
  intro x
  obtain ⟨y, hy⟩ := hφ.surjective_spaComap hff
    ⟨x.val, by rw [Pair.powerBounded_plus]; exact x.property⟩
  refine ⟨⟨y.val, by rw [← Pair.powerBounded_plus]; exact y.property⟩, Subtype.ext ?_⟩
  rw [pull, spaComap_val, ← e]
  exact (φ.spaComap_val y).symm.trans (congrArg Subtype.val hy)

theorem limit_surjective (s : K) (hs : IsUnit s) (he : c = s ^ p) (i : ℕ) :
    Function.Surjective (pull (inclA p c i) (inclA_continuous p c i)) :=
  projection_surjective (incl p c) (incl_continuous p c) (inclA p c) (inclA_embedding p c)
    (incl_compat p c) (limit_comparison p c).1 (step_surjective p c s hs he) i

end ScottishTwentyOne.Gauss
end
