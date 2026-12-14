module

public import LocalPerfectoid.Questions.Q32.IndWeier32

/-!
# Weierstrass induction in the original coordinates

Equivalently, leave the ideal unchanged and transport the coefficient map
and the distinguished variable along the isometric automorphism.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndWeier32

private lemma transport {R U V : Type} [CommRing R] [CommRing U] [CommRing V] [Algebra R U]
    (e : U ≃+* V) (J : Ideal V) (x : U)
    (hfin : Module.Finite R (U ⧸ J.comap e.toRingHom))
    (f : Polynomial R) (hf : Polynomial.aeval x f ∈ J.comap e.toRingHom)
    (hr : ∀ u : U, ∃ a : Polynomial R, a.degree < ↑f.natDegree ∧
          Polynomial.aeval x f ∣ u - Polynomial.aeval x a) :
    letI : Algebra R V := (e.toRingHom.comp (algebraMap R U)).toAlgebra
    Module.Finite R (V ⧸ J) ∧ Polynomial.aeval (e x) f ∈ J ∧
      ∀ u : V, ∃ a : Polynomial R, a.degree < ↑f.natDegree ∧
          Polynomial.aeval (e x) f ∣ u - Polynomial.aeval (e x) a := by
  let : Algebra R V := (e.toRingHom.comp (algebraMap R U)).toAlgebra
  let e' : U ≃ₐ[R] V := AlgEquiv.ofCommutes e (fun _ => rfl)
  let q := Ideal.quotientEquivAlg (J.comap e.toRingHom) J e'
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective J).symm
  refine ⟨Module.Finite.of_surjective q.toLinearEquiv.toLinearMap q.surjective,?_,?_⟩
  · change Polynomial.aeval (e' x) f ∈ J
    rwa [Polynomial.aeval_algHom_apply]
  · intro u
    obtain ⟨a,ha,hdiv⟩ := hr (e'.symm u)
    refine ⟨a,ha,?_⟩
    change Polynomial.aeval (e' x) f ∣ u - Polynomial.aeval (e' x) a
    rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply]
    simpa only [map_sub, e'.apply_symm_apply] using map_dvd e' hdiv

local notation:max "Disc" σ:max K:max =>
  MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ => 1)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {σ : Type} [Finite σ]
local notation "S" => Disc σ K
local notation "T" => Disc (Option σ) K

/-- The original ideal contains an evaluation of a monic polynomial in the new
variable over the new coefficient subalgebra. Division by this element gives
polynomial representatives of strictly smaller degree. -/
theorem change_original (J : Ideal T) (hJ : J ≠ ⊥) :
    ∃ e : T ≃ₐ[K] T, Isometry e ∧ Isometry e.symm ∧
      letI : Algebra S T := (e.toAlgHom.comp (inc K σ)).toRingHom.toAlgebra
      Module.Finite S (T ⧸ J) ∧ ∃ f : Polynomial S, f.Monic ∧
        Polynomial.aeval (e (var K σ)) f ∈ J ∧
        ∀ u : T, ∃ a : Polynomial S, a.degree < ↑f.natDegree ∧
          Polynomial.aeval (e (var K σ)) f ∣ u - Polynomial.aeval (e (var K σ)) a := by
  obtain ⟨e,he,he',hfin,f,hf,hmem,hr⟩ := change_monic J hJ
  obtain ⟨hfin',hmem',hr'⟩ := transport e.toRingEquiv J (var K σ) hfin f hmem hr
  exact ⟨e,he,he',hfin',f,hf,hmem',hr'⟩

end LocalPerfectoid.ScottishBook.IndWeier32
