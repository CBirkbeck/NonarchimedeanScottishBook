module
public import LocalPerfectoid.Questions.Q20.PrimeCover
public import LocalPerfectoid.Questions.Q20.Mono

/-! # Descent from ordinary cyclic splitting algebras of order p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent

variable {A B R ι : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [CommRing R] [Algebra A R]
    [Algebra.IsIntegral A R] [Fintype ι]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A] (hu : IsUnit (p : A))
    (hs : SwanSeminormal B)
local notation "G" => Multiplicative (ZMod p)

/-- Purely algebraic splitting condition. The algebra may depend on the element. -/
def Split (p : ℕ) (b : B) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : Algebra.IsIntegral A D)
    (g : D →ₐ[A] D) (n : ℕ) (x : Fin n → D) (F : A[X]),
    Injective (algebraMap A D) ∧ (∀ z, g^[p] z = z) ∧
    (∀ z, g z = z → ∃ a, z = algebraMap A D a) ∧
    aeval b F = 0 ∧ F.map (algebraMap A D) = ∏ i, (X - C (x i))

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [Algebra.IsIntegral A R] in
private lemma factor {P : Type} [CommRing P] [Algebra A P] (ρ : R →ₐ[A] P)
    {F : A[X]} {x : ι → R} (hx : F.map (algebraMap A R) = ∏ i, (X - C (x i))) :
    F.map (algebraMap A P) = ∏ i, (X - C (ρ (x i))) := by
  have h := congrArg (Polynomial.map ρ.toRingHom) hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A R) = algebraMap A P from
    RingHom.ext ρ.commutes] at h
  simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] using h

include hu hs in
theorem perfectoid (h : ∀ b : plus A B, Split (A := A) p b.val)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  apply perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨R, _, _, _, g, n, x, F, hi, hg, hf, hb, hx⟩ := h b
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, ⟨ρ⟩⟩ := cover hu hi g hg hf
  exact scaled_of_splitting G he v b hs _ F hb (factor ρ hx)

include hu hs in
theorem monogenic (hi : Injective (algebraMap A R)) (g : R →ₐ[A] R)
    (hg : ∀ z, g^[p] z = z) (hf : ∀ z, g z = z → ∃ a, z = algebraMap A R a)
    (b : B) (h : Surjective (aeval (R := A) b)) (F : A[X]) (hb : aeval b F = 0)
    (x : ι → R) (hx : F.map (algebraMap A R) = ∏ i, (X - C (x i)))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, ⟨ρ⟩⟩ := cover hu hi g hg hf
  exact perfectoid_monogenic G he hs b h F hb _ (factor ρ hx) w hw

end ScottishTwenty.Envelope
end
