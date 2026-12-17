module
public import LocalPerfectoid.Questions.Q20.TraceAction
public import LocalPerfectoid.Questions.Q20.OrbitCompare
public import LocalPerfectoid.Questions.Q20.FiniteCompletion

/-! # Equivariant quotients and geometric invariance -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function MulSemiringAction

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]

variable [SMulCommClass G A B] [Algebra.IsInvariant A B G]

omit [Fintype G] [Algebra.IsInvariant A B G] in
private lemma stable (I : Ideal A) (g : G) :
    (I.map (algebraMap A B)).radical ≤
      (I.map (algebraMap A B)).radical.comap (toRingHom G B g) := by
  rw [Ideal.comap_radical]
  apply Ideal.radical_mono
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  exact le_of_eq (congrArg (fun f ↦ I.map f) (RingHom.ext fun a ↦ smul_algebraMap g a))

omit [Fintype G] [Algebra.IsInvariant A B G] in
lemma quotient_action (I : Ideal A) :
    let J := (I.map (algebraMap A B)).radical
    ∃ _ : MulSemiringAction G (B ⧸ J), ∀ g : G, ∀ b : B,
      Ideal.Quotient.mk J (g • b) = g • Ideal.Quotient.mk J b := by
  intro J
  let f := fun g : G ↦ Ideal.quotientMap J (toRingHom G B g) (stable G I g)
  have h (g : G) (x : B) :
      f g (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J (g • x) := rfl
  have h1 (x : B ⧸ J) : f 1 x = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [h, one_smul]
  have hm (g k : G) (x : B ⧸ J) : f (g * k) x = f g (f k x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [h, h, h, mul_smul]
  obtain ⟨act, he⟩ := action G f h1 hm
  exact ⟨act, fun g b ↦ (he g (Ideal.Quotient.mk J b)).symm⟩

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D] [MulSemiringAction G D]
    (φ : A →+* R) (j : B →+* D) (hj : Surjective j)
    (he : ∀ g : G, ∀ x, j (g • x) = g • j x)
    (hc : ∀ a : A, j (algebraMap A B a) = algebraMap R D (φ a))

include he hc in
omit [Fintype G] [Algebra.IsInvariant A B G] in
lemma action_comm (hφ : Surjective φ) : SMulCommClass G R D := by
  apply Solvable.comm_of_fix
  intro g r
  obtain ⟨a, rfl⟩ := hφ r
  rw [← hc, ← he, smul_algebraMap]

include hj he hc in
omit [SMulCommClass G A B] in
theorem quotient_invariant [IsReduced D] [Algebra.IsIntegral R D]
    (hi : Injective (algebraMap R D)) (hs : SwanSeminormal R)
    (hf : ∀ (q : Ideal R) [q.IsPrime], PerfectField q.ResidueField) :
    Algebra.IsInvariant R D G := by
  constructor
  intro x hx
  apply Descent.geometric hi hs hf x
  intro K _ _ f k hk
  obtain ⟨g, hg⟩ := Vertical.conjugate G (A := A) (f.comp j) (k.comp j)
    (RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, hc]
      exact DFunLike.congr_fun hk _)
  obtain ⟨x, rfl⟩ := hj x
  have h := hg x
  rw [RingHom.comp_apply, RingHom.comp_apply, he, hx] at h
  exact h

end ScottishTwenty.Shell
end
