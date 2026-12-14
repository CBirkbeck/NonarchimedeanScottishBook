module

public import LocalPerfectoid.Questions.Q32.IndRegular32
public import LocalPerfectoid.Questions.Q32.IndWeier32
public import LocalPerfectoid.Questions.Q32.IndLift32
public import LocalPerfectoid.Questions.Q32.IndLower32
public import LocalPerfectoid.Questions.Q32.IndAlg32

/-!
# Flatness and closedness for arbitrary coefficient ideals

We induct on the number of active variables, keeping the ambient ring
and all rational charts. In the prime step the coefficient contraction
may be nonzero. Regularity is applied on precisely this quotient.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Ind32
open TauCeti.Huber TauCeti.Perfectoid Desc32 IndWeier32

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {U : Type} [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsTateRing U] [CompleteSpace U] [T2Space U] [IsStablyUniform U]
    {σ : Type}

set_option maxHeartbeats 2800000

omit [IsStablyUniform U] in
private theorem base [IsEmpty σ] (b : Disc K σ →+* U) (J : Ideal (Disc K σ)) :
    IdealCondition J b := by
  classical
  have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : σ => 1)
  intro D _ _ _ _ t ht
  by_cases hJ : J = ⊥
  · subst J
    exact ideal_bot b ht
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff J).mp hJ
  let a := MvPowerSeries.coeff 0 x.val
  have he : algebraMap K (Disc K σ) a = x := by
    apply Subtype.ext
    change MvPowerSeries.C a = x.val
    ext d
    have hd : d = 0 := by ext i; exact isEmptyElim i
    rw [hd,MvPowerSeries.coeff_C,ite_eq_left rfl]
  have ha : a ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact hx0 he.symm
  have hu : IsUnit x := he ▸ (isUnit_iff_ne_zero.mpr ha).map (algebraMap K (Disc K σ))
  rw [Ideal.eq_top_of_isUnit_mem J hx hu]
  exact (ideal_oka b).top ht

local notation "S" => Disc K σ
local notation "T" => Disc K (Option σ)

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
include p

private theorem step [Finite σ] (ih : ∀ b : S →+* U, Lift K b → ∀ I, IdealCondition I b)
    (b : T →+* U) (hb : Lift K b) (J : Ideal T) : IdealCondition J b := by
  have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : σ => 1)
  have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : Option σ => 1)
  intro D₀ _ _ _ _ t₀ ht₀
  refine ideal_of_primes b ?_ J ht₀
  clear! D₀
  intro P hp D₀ _ _ _ _ t₀ ht₀
  by_cases hP : P = ⊥
  · subst P
    exact ideal_bot b ht₀
  obtain ⟨e,he,he',hfin,f,hf,hj,hr⟩ := change_monic P hP
  refine reindex e.toRingEquiv (J := P) ?_ ht₀
  clear! D₀
  let Q := P.comap e.toRingEquiv.toRingHom
  have _ : Q.IsPrime := hp.comap _
  have hb' := hb.pre_equiv e he he'
  have hI := ih _ hb'.lower
  intro D _ _ _ _ t ht
  have _ := ht.addGroup
  have _ := ht.complete
  have _ := ht.hausdorff
  let _ := t.toAlgebra
  let _ := (t.comp (inc K σ).toRingHom).toAlgebra
  have _ : IsScalarTower S T D := IsScalarTower.of_algebraMap_eq' rfl
  have ht' := ht.pre (inc K σ).toRingHom
  have _ : Module.Flat S D := (good_all _ hI ⊥ ht').2
  have hc (I : Ideal S) : IsClosed (I.map (algebraMap S D) : Set D) := (hI I ht').1
  refine IndAlg32.step hc Q (var K σ) (Polynomial.aeval (var K σ) f) hj
    (Polynomial.aeval_mem_adjoin_singleton _ _) ?_ ?_
  · intro u
    obtain ⟨a,_,ha⟩ := hr u
    exact ⟨_,Polynomial.aeval_mem_adjoin_singleton _ _,ha⟩
  · exact regular p hb' ht (Q.comap (algebraMap S T)) (hI _) f hf

/-- Every coefficient ideal extends to a closed ideal on every chart, with
vanishing first Tor. No smoothness or reducedness is assumed. -/
theorem ideals (σ : Type) [Finite σ] (b : Disc K σ →+* U) (hb : Lift K b)
    (J : Ideal (Disc K σ)) : IdealCondition J b := by
  refine Finite.induction_empty_option
    (P := fun τ => ∀ c : Disc K τ →+* U, Lift K c → ∀ I, IdealCondition I c)
    ?_ (fun c _ => base c) (fun {_} _ ih => step p ih) σ b hb J
  intro α β a ih c h I
  let e : Disc K α ≃ₐ[K] Disc K β :=
    MvPowerSeries.IsRestricted.renameAlgEquiv a (fun _ : β => 1)
  have he : Isometry e := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact MvPowerSeries.IsRestricted.norm_renameAlgEquiv a _ _
  have hi : Isometry e.symm := Isometry.of_dist_eq fun x y => by
    rw [← he.dist_eq (e.symm x) (e.symm y),e.apply_symm_apply,e.apply_symm_apply]
  intro D _ _ _ _ t ht
  exact reindex e.toRingEquiv (J := I) (fun {_} _ _ _ _ {_} hv => ih _ (h.pre_equiv e he hi) _ hv) ht

end LocalPerfectoid.ScottishBook.Ind32
