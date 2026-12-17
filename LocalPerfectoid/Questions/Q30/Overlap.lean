module

public import LocalPerfectoid.Questions.Q30.Local
public import LocalPerfectoid.Questions.Q30.Expansion
public import LocalPerfectoid.Questions.Q30.ThirtyNextDifference

/-!
# A scalar correction criterion for the graph at a cut

First solve for the empty coefficient alone. This produces a lift to
the constrained summand of the overlap, without assuming density of
graph lifts. Expand each of the finitely many free coefficients in
grouped Laurent terms, and use the contraction of all remaining
derivatives to lift the error estimate. The scalar correction argument
then gives the difference map on the entire overlap.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph.Interval

open Correction Patching IsUltrametricDist

variable {R B C : Type} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing B] [NormedCommRing C] [IsUltrametricDist B] [IsUltrametricDist C]
    [CompleteSpace B] [CompleteSpace C] {G : Tests R} {F : Finset ℕ}

/-- Apply the empty coefficient to an interval section. -/
def emptyCoeff (G : Tests R) (F : Finset ℕ) : ring G F →+* R :=
  (scalar (mute G F)).comp (retract G F)

theorem emptyCoeff_eq (x : ring G F) :
    emptyCoeff G F x = Ambient.coeff x.val ∅ := part_empty x

theorem emptyCoeff_cont (G : Tests R) (F : Finset ℕ) : Continuous (emptyCoeff G F) := by
  apply AddMonoidHomClass.continuous_of_bound _ 1
  intro x
  rw [one_mul, emptyCoeff_eq]
  exact Ambient.coeff_le x.val _

theorem scalar_part (x : ring G F) (J : F.powerset) :
    scalar (mute G F) (part x J (Finset.mem_powerset.mp J.property)) =
      Ambient.coeff x.val J.val := by
  change (if Disjoint (∅ : Finset ℕ) F then Ambient.coeff x.val (∅ ∪ J.val) else 0) = _
  simp

theorem coeff_embed_free (x : RingOf (mute G F)) (s : Finset ℕ) (hs : s ⊆ F)
    (hne : s ≠ ∅) : Ambient.coeff (embed G F x).val s = 0 := by
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have h := test x i (s.erase i) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hi] at h
  change G.res i (atSet s x) = (if i ∈ F then 0 else G.d i) (atSet (s.erase i) x) at h
  rw [ite_eq_left (hs hi)] at h
  exact G.inj i (h.trans (map_zero _).symm)

theorem epsilon_le_one [NormOneClass R] (G : Tests R) (F : Finset ℕ) (J : F.powerset) :
    ‖epsilon G F J‖ ≤ 1 := by
  apply Ambient.norm_le (epsilon G F J).val
  intro s
  rw [coeff_epsilon]
  split <;> simp

variable {f : B →+* ring G F} {g : C →+* ring G F} {M c : ℝ}

/-- Solve the empty coefficient problem first. The zero conditions on
the other free coefficients are unnecessary in this step. -/
theorem scalar_surjective (hf : Endpoint f) (hg : Endpoint g)
    (hM : 0 < M) (hc : 0 < c) (hc' : c < 1) (S : Set R)
    (expand : ∀ y : R, ∃ (n : ℕ) (v : Fin n → R), (∀ i, v i ∈ S) ∧
      (∀ i, ‖v i‖ ≤ ‖y‖) ∧ ‖y - ∑ i, v i‖ ≤ c * ‖y‖)
    (step : ∀ y ∈ S, ∃ b d, ‖b‖ ≤ M * ‖y‖ ∧ ‖d‖ ≤ M * ‖y‖ ∧
      ‖y - Ambient.coeff (f b - g d).val ∅‖ ≤ c * ‖y‖) :
    Function.Surjective (scalar (mute G F)) := by
  let L : B × C →+ ↥(ring G F) :=
    f.toAddMonoidHom.comp (.fst B C) - g.toAddMonoidHom.comp (.snd B C)
  let T := (emptyCoeff G F).toAddMonoidHom.comp L
  have hL : Continuous L :=
    (hf.continuous.comp continuous_fst).sub (hg.continuous.comp continuous_snd)
  have hT : Continuous T := (emptyCoeff_cont G F).comp hL
  have : IsUltrametricDist (B × C) := by
    apply isUltrametricDist_of_forall_norm_add_le_max_norm
    intro a b
    simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
    exact max_le
      ((norm_add_le_max _ _).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((norm_add_le_max _ _).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
  have h : Function.Surjective T := by
    apply onto_of_terms T hT hM.le hc.le hc' S expand
    intro y hy
    obtain ⟨b, d, hb, hd, he⟩ := step y hy
    refine ⟨(b, d), max_le hb hd, ?_⟩
    change ‖y - emptyCoeff G F (f b - g d)‖ ≤ _
    rwa [emptyCoeff_eq]
  intro y
  obtain ⟨z, hz⟩ := h y
  exact ⟨retract G F (L z), hz⟩

/-- The reduced overlap terms associated to ordinary scalar terms. -/
def liftedTerms (G : Tests R) (F : Finset ℕ) (S : Set R) : Set ↥(ring G F) :=
  {x | ∃ y : RingOf (mute G F), scalar (mute G F) y ∈ S ∧ embed G F y = x}

omit [IsUltrametricDist B] [IsUltrametricDist C] [CompleteSpace B] [CompleteSpace C] in
theorem lift_step
    (hcontract : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (hc : 0 < c) (S : Set R)
    (step : ∀ y ∈ S, ∃ b d, ‖b‖ ≤ M * ‖y‖ ∧ ‖d‖ ≤ M * ‖y‖ ∧
      ‖y - Ambient.coeff (f b - g d).val ∅‖ ≤ c * ‖y‖ ∧
      ∀ s ⊆ F, s ≠ ∅ → Ambient.coeff (f b - g d).val s = 0) :
    ∀ y ∈ liftedTerms G F S, ∃ b d, ‖b‖ ≤ M * ‖y‖ ∧ ‖d‖ ≤ M * ‖y‖ ∧
      ‖y - (f b - g d)‖ ≤ c * ‖y‖ := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨b, d, hb, hd, h₀, he⟩ := step _ hy
  have hn : ‖embed G F y‖ = ‖scalar (mute G F) y‖ := mute_norm hcontract y
  refine ⟨b, d, ?_, ?_, ?_⟩
  · rwa [hn]
  · rwa [hn]
  apply norm_le_of_free hcontract
  intro s hs
  change ‖Ambient.coeff (embed G F y).val s - Ambient.coeff (f b - g d).val s‖ ≤ _
  by_cases h : s = ∅
  · rw [h, hn]
    exact h₀
  rw [coeff_embed_free y s hs h, he s hs h, sub_zero, norm_zero]
  exact mul_nonneg hc.le (norm_nonneg _)

/-- Expand all free coefficients at once. Multiplying a constrained
term by a free basis monomial preserves its norm. -/
theorem lift_expansion
    (hcontract : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (hsurj : Function.Surjective (scalar (mute G F)))
    (hc : 0 < c) (S : Set R)
    (expand : ∀ y : R, ∃ (n : ℕ) (v : Fin n → R), (∀ i, v i ∈ S) ∧
      (∀ i, ‖v i‖ ≤ ‖y‖) ∧ ‖y - ∑ i, v i‖ ≤ c * ‖y‖) (x : ring G F) :
    ∃ (n : ℕ) (j : Fin n → F.powerset) (v : Fin n → ↥(ring G F)),
      (∀ i, v i ∈ liftedTerms G F S ∧ ‖v i‖ = ‖epsilon G F (j i) * v i‖) ∧
      (∀ i, ‖v i‖ ≤ ‖x‖) ∧ ‖x - ∑ i, epsilon G F (j i) * v i‖ ≤ c * ‖x‖ := by
  let good (z : ring G F) := ∃ (J : F.powerset) (u : RingOf (mute G F)),
    scalar (mute G F) u ∈ S ∧ ‖u‖ ≤ ‖x‖ ∧ epsilon G F J * embed G F u = z
  let y (J : F.powerset) := part x J (Finset.mem_powerset.mp J.property)
  have hy (J : F.powerset) : ‖scalar (mute G F) (y J)‖ ≤ ‖x‖ := by
    unfold y
    rw [scalar_part]
    exact Ambient.coeff_le x.val _
  have hex (J : F.powerset) : ∃ z, SumOf good z ∧
      ‖epsilon G F J * embed G F (y J) - z‖ ≤ c * ‖x‖ := by
    obtain ⟨n, v, hv, hb, hr⟩ := expand (scalar (mute G F) (y J))
    choose u hu using fun i ↦ hsurj (v i)
    let z (i : Fin n) := epsilon G F J * embed G F (u i)
    refine ⟨∑ i, z i, ⟨n, z, fun i ↦ ⟨J, u i, ?_, ?_, rfl⟩, rfl⟩, ?_⟩
    · rw [hu]; exact hv i
    · rw [mute_norm hcontract, hu]
      exact (hb i).trans (hy J)
    unfold z
    rw [← Finset.mul_sum, ← map_sum, ← mul_sub, ← map_sub,
      norm_epsilon_mul_embed hcontract, mute_norm hcontract, map_sub, map_sum]
    simp only [hu]
    exact hr.trans (mul_le_mul_of_nonneg_left (hy J) hc.le)
  choose z hz he using hex
  obtain ⟨n, u, hu, h⟩ := SumOf.sum Finset.univ z (fun i _ ↦ hz i)
  unfold good at hu
  choose j v hv hb hu using hu
  refine ⟨n, j, fun i ↦ embed G F (v i), fun i ↦ ⟨⟨v i, hv i, rfl⟩, ?_⟩, hb, ?_⟩
  · exact (norm_epsilon_mul_embed hcontract (j i) (v i)).symm
  have hsum := norm_sum_le_of_forall_le_of_nonneg
    (s := Finset.univ) (f := fun J ↦ epsilon G F J * embed G F (y J) - z J)
    (mul_nonneg hc.le (norm_nonneg x)) (fun J _ ↦ he J)
  rw [Finset.sum_sub_distrib, show ∑ J, epsilon G F J * embed G F (y J) = x from expansion x]
    at hsum
  simp only [hu, h]
  exact hsum

/-- The graph difference is onto if the ordinary expansion admits
uniform single-step corrections with vanishing nonempty free coefficients.
A supply of graph lifts of ordinary terms is a consequence. -/
theorem difference_of_step [NormOneClass R] (hf : Endpoint f) (hg : Endpoint g)
    (hcontract : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (hM : 0 < M) (hc : 0 < c) (hc' : c < 1) (S : Set R)
    (expand : ∀ y : R, ∃ (n : ℕ) (v : Fin n → R), (∀ i, v i ∈ S) ∧
      (∀ i, ‖v i‖ ≤ ‖y‖) ∧ ‖y - ∑ i, v i‖ ≤ c * ‖y‖)
    (step : ∀ y ∈ S, ∃ b d, ‖b‖ ≤ M * ‖y‖ ∧ ‖d‖ ≤ M * ‖y‖ ∧
      ‖y - Ambient.coeff (f b - g d).val ∅‖ ≤ c * ‖y‖ ∧
      ∀ s ⊆ F, s ≠ ∅ → Ambient.coeff (f b - g d).val s = 0) :
    ∀ y, ∃ b d, f b - g d = y := by
  have hsurj := scalar_surjective hf hg hM hc hc' S expand (fun y hy ↦ by
    obtain ⟨b, d, hb, hd, h₀, _⟩ := step y hy
    exact ⟨b, d, hb, hd, h₀⟩)
  exact difference_of_scalar_terms hf hg hM hc hc' (epsilon G F) (epsilon_le_one G F)
    (liftedTerms G F S) (lift_expansion hcontract hsurj hc S expand)
    (lift_step hcontract hc S step)

end ScottishThirty.Graph.Interval
