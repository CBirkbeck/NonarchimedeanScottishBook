module
public import LocalPerfectoid.Questions.Q20.CycloDescent
public import LocalPerfectoid.Questions.Q20.CycloMap
public import LocalPerfectoid.Questions.Q20.CycloParameter
public import LocalPerfectoid.Questions.Q20.WildCyclic

/-! # Wild cyclic descent with no roots of unity assumed -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]
    (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (g : B →ₐ[A] B)
    (hg : ∀ z, g^[p] z = z) (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "E" => Ext p A
local notation "F" => Ext p B
local notation "L" => plus A (E)
local notation "R" => plus A (F)

private lemma transport {C D U : Type} [CommRing C] [CommRing D] [CommRing U]
    [Algebra C D] [Algebra C U] (f : D →ₐ[C] U) {x : D} (h : IsIntegral C x) :
    IsIntegral C (f x) := by
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨a, ha, ?_⟩
  rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hx, map_zero]

include hu hs hi hg hf in
theorem frobenius [Nontrivial A] : ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  have := hi.nontrivial
  have hu' : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  have he : IsUnit (p : E) := by rw [← map_natCast (algebraMap A (E))]; exact hu.map _
  have hF : IsUnit (p : F) := by rw [← map_natCast (algebraMap B (F))]; exact hu'.map _
  let j : E →ₐ[S] F :=
    { changeBase p (algebraMap A B) with
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply (S) A (E), IsScalarTower.algebraMap_apply (S) B (F),
          IsScalarTower.algebraMap_apply (S) A B]
        exact change_coeff p _ _ }
  let G : F →ₐ[S] F :=
    { changeBase p g.toRingHom with
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply (S) B (F), IsScalarTower.algebraMap_apply (S) A B]
        exact (change_coeff p _ _).trans (congrArg (algebraMap B (F)) (g.commutes _)) }
  have hG (a : E) : G (j a) = j a := by
    change changeBase p g.toRingHom (changeBase p (algebraMap A B) a) = _
    rw [change_comp, show g.toRingHom.comp (algebraMap A B) = algebraMap A B from
      RingHom.ext g.commutes]
    rfl
  let i : L →+* R := ((j.comp (L).val).codRestrict (R) (fun x ↦
    transport j x.property)).toRingHom
  let G' : R →ₐ[S] R := (G.comp (R).val).codRestrict (R) (fun x ↦
    transport G x.property)
  let _ := i.toAlgebra
  let σ : R →ₐ[L] R :=
    { G'.toRingHom with commutes' := fun x ↦ Subtype.ext (hG x.val) }
  have hσ (x : R) : σ^[p] x = x := by
    have ht (k : ℕ) : (σ^[k] x).val = (changeBase p g.toRingHom)^[k] x.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    exact Subtype.ext ((ht p).trans (change_period p g.toRingHom p hg x.val))
  have hfix (x : R) (hx : σ x = x) : ∃ a : L, x = algebraMap (L) (R) a := by
    obtain ⟨a, ha⟩ := change_fixed p (algebraMap A B) g.toRingHom hf x.val
      (congrArg Subtype.val hx)
    have ha' : IsIntegral (S) a := by
      let _ := j.toRingHom.toAlgebra
      have : IsScalarTower (S) (E) (F) := IsScalarTower.of_algebraMap_eq
        (fun a ↦ (j.commutes a).symm)
      apply IsIntegral.tower_bot (show Function.Injective (algebraMap (E) (F)) from
        change_injective p _ hi)
      change IsIntegral (S) (changeBase p (algebraMap A B) a)
      rw [← ha]; exact x.property
    exact ⟨⟨a, ha'⟩, Subtype.ext ha⟩
  have := integral p hu
  obtain ⟨D⟩ := data_of_integral p (L)
  obtain ⟨ζ, hz, ha⟩ := parameter_exists p hu
  choose r hr hd using Branch.parameter D he ha
  exact descend hu' (Tail.perfect D σ hσ hfix hF
    (Tame.swan_plus (A := A) (swan p hu' hs)) ζ hz r hr hd)

include hu hs hi hg hf in
/-- No cyclotomic parameter or unramifiedness is required. -/
theorem perfectoid [Algebra.IsIntegral A B] (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) («R» := A)
  apply completion_of_surjective B w hw v hv hd
  intro x
  cases subsingleton_or_nontrivial A with
  | inl ha =>
    have : Subsingleton B := Module.subsingleton A B
    exact ⟨0, 0, Subtype.ext (Subsingleton.elim _ _)⟩
  | inr ha =>
    obtain ⟨y, hy⟩ := frobenius hu hs hi g hg hf x
    refine ⟨y, dvd_trans ?_ hy⟩
    simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S) (T)) hd

end ScottishTwenty.Cyclo
end
