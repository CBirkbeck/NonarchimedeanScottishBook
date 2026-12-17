module

public import LocalPerfectoid.Questions.Q25.Eventual

/-! # Invariance of valuation paths under passage to a reduced iterate image -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open Function Topology TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (n : ℕ)

local notation "J" => equations f n
local notation "α" => Ideal.Quotient.mk (equations f n)
local notation "g" => AlgHom.toRingHom (next f n)

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] in
theorem comm (m : ℕ) :
    (g ^ m).comp α = (α).comp (f.toRingHom ^ m) := by
  ext x
  rw [RingHom.comp_apply, RingHom.comp_apply]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ' f.toRingHom]
    exact (congrArg g ih).trans (next_mk _ _ _)

omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace A] in
theorem support (v : Isometric.compatible f.toRingHom) (i : ℕ) :
    J ≤ (v.val i).val.supp := by
  have he := v.property i (i + n) (Nat.le_add_right _ _)
  rw [step, Nat.add_sub_cancel_left] at he
  rw [← he, supp_comap]
  intro x hx
  change (f.toRingHom ^ n) x ∈ (v.val (i + n)).val.supp
  rw [pow_apply]
  exact nilradical_le_prime _ hx

variable [IsClosed (equations f n : Set A)]

include hA in
/-- Even when the quotient enlarges the power-bounded subring, every
valuation on a path still obeys all the enlarged inequalities. -/
theorem lift_point (v : Isometric.compatible f.toRingHom) (i : ℕ) :
    ∃ w : spa (powerBoundedSubring (Q f n)), comap α w.val = (v.val i).val := by
  have h := support f n v i
  refine ⟨⟨quotientLift J h, (mem_spa_iff _ _).mpr ⟨?_, ?_⟩⟩, comap_quotientLift J h⟩
  · exact ((mem_spa_iff _ _).mp (v.val i).property).1.quotientLift J h
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he := v.property i (i + n) (Nat.le_add_right _ _)
  rw [step, Nat.add_sub_cancel_left] at he
  rw [← map_one α, ← comap_vle, comap_quotientLift, ← he, comap_vle, map_one]
  exact ((mem_spa_iff _ _).mp (v.val (i + n)).property).2 _ (bounded_iterate hA f n x hy)

variable [IsTateRing A]

omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace A] [IsClosed (equations f n : Set A)] in
theorem bounded_mk (x : A) (hx : x ∈ powerBoundedSubring A) :
    α x ∈ powerBoundedSubring (Q f n) :=
  mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp hx).map_of_isTateRing
    (show Continuous α from continuous_quotient_mk').continuousAt)

include hA in
/-- Quotient pullback identifies paths homeomorphically, at every iterate
and for valuations of arbitrary rank. -/
theorem paths :
    ∃ H : Isometric.compatible g ≃ₜ Isometric.compatible f.toRingHom,
      ∀ v i, ((H v).val i).val = comap α (v.val i).val := by
  let j := spaComap α continuous_quotient_mk' (powerBoundedSubring A)
    (powerBoundedSubring (Q f n)) (bounded_mk f n)
  have hjv (u : spa (powerBoundedSubring (Q f n))) : (j u).val = comap α u.val :=
    spaComap_val _ _ _ _ _ _
  have hj : IsEmbedding j := isEmbedding_spaComap _ _ _ _ _ (isEmbedding_comap_quotientMk J)
  have eq (i k : ℕ) (hik : i ≤ k) (w : Spv (Q f n)) :
      comap (step f.toRingHom i k hik) (comap α w) =
        comap α (comap (step g i k hik) w) := by
    rw [comap_comap, comap_comap, step, step, comm]
  let L : Isometric.compatible g → Isometric.compatible f.toRingHom :=
    fun w ↦ ⟨fun i ↦ j (w.val i), fun i k hik ↦ by
      rw [hjv, hjv, eq, w.property i k hik]⟩
  have hL : IsEmbedding L := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact (IsEmbedding.piMap (fun _ : ℕ ↦ hj)).comp IsEmbedding.subtypeVal
  have hsurj : Surjective L := by
    intro v
    choose w hw using lift_point hA f n v
    have hw' : w ∈ Isometric.compatible g := by
      intro i k hik
      apply (isEmbedding_comap_quotientMk J).injective
      rw [← eq, hw, hw]
      exact v.property i k hik
    exact ⟨⟨w, hw'⟩, Subtype.ext (funext fun i ↦ Subtype.ext ((hjv _).trans (hw i)))⟩
  refine ⟨hL.toHomeomorphOfSurjective hsurj, fun v i ↦ ?_⟩
  rw [IsEmbedding.toHomeomorphOfSurjective_apply]
  exact hjv _

end ScottishTwentyFive.Eventual
end
