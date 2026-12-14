module

public import LocalPerfectoid.Questions.Q32.IndWeier32Base

/-!
# Weierstrass induction for Problem 32

A triangular change of variables makes a nonzero member of the ideal
distinguished. Preparation gives an actual monic polynomial in the ideal.
Division gives polynomial representatives already modulo that one element,
before passing to the whole ideal. Both directions of the coordinate change
are isometries for the Gauss norm.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndWeier32

open MvPowerSeries TauCeti.MvPowerSeries
local notation:max "Disc" σ:max K:max =>
  MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ => 1)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {σ : Type}

local notation "S" => Disc σ K
local notation "T" => Disc (Option σ) K
set_option maxHeartbeats 2800000

lemma distinguished (I : Ideal T) {g : T} (hg : g ∈ I) {s : ℕ}
    (hd : TauCeti.PowerSeries.IsMulDistinguished 1 s (restrictedOptionEquiv g).val) :
    Module.Finite S (T ⧸ I) ∧
      ∃ f : Polynomial S, f.Monic ∧ f.natDegree = s ∧
        Polynomial.aeval (var K σ) f ∈ I ∧
        ∀ u : T, ∃ a : Polynomial S, a.degree < ↑s ∧
          Polynomial.aeval (var K σ) f ∣ u - Polynomial.aeval (var K σ) a := by
  have ht : Module.IsTorsionBy T (T ⧸ I) g := by
    intro x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hg,zero_mul]
  have hfin : Module.Finite S (T ⧸ I) := finite_of_isTorsionBy_restrictedOption (g := g) hd ht
  obtain ⟨b,f,hb,hf,-,he⟩ :=
    exists_isNormMulUnit_isMonicOfDegree_mul_eq_of_isMulDistinguished (g := g) hd
  rw [← aeval_var] at he
  refine ⟨hfin,f,hf.monic,hf.natDegree_eq,?_,?_⟩
  · have hx := I.mul_mem_left (↑hb.isUnit.unit⁻¹) hg
    rwa [←he,←mul_assoc,hb.isUnit.val_inv_mul,one_mul] at hx
  · intro u
    let E := restrictedOptionQuotientRemainderEquiv (g := g) hd
    let a := E (Ideal.Quotient.mk (Ideal.span {g}) u)
    refine ⟨a.val,Polynomial.mem_degreeLT.mp a.property,?_⟩
    have heq := restrictedOptionQuotientRemainderEquiv_symm_apply (g := g) hd a
    rw [← aeval_var] at heq
    have hdiv : g ∣ u - Polynomial.aeval (var K σ) a.val :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
        ((E.symm_apply_apply (Ideal.Quotient.mk (Ideal.span {g}) u)).symm.trans heq))
    exact dvd_trans (by rw [←he]; exact dvd_mul_left _ _) hdiv

variable [Finite σ]

/-- Monic polynomial and bounded-degree representatives in changed coordinates. -/
theorem change_monic (J : Ideal T) (hJ : J ≠ ⊥) :
    ∃ e : T ≃ₐ[K] T, Isometry e ∧ Isometry e.symm ∧
      Module.Finite S (T ⧸ J.comap e.toRingEquiv.toRingHom) ∧
      ∃ f : Polynomial S, f.Monic ∧
        Polynomial.aeval (var K σ) f ∈ J.comap e.toRingEquiv.toRingHom ∧
        ∀ u : T, ∃ a : Polynomial S, a.degree < ↑f.natDegree ∧
          Polynomial.aeval (var K σ) f ∣ u - Polynomial.aeval (var K σ) a := by
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff J).mp hJ
  obtain ⟨α,hα,s,hd,hu⟩ := exists_restrictedTriangularEquiv_isDistinguished_isUnit x hx0
  let b := restrictedTriangularEquiv (R := K) α hα
  have hb : Isometry b := Isometry.of_dist_eq fun y z => by
    rw [dist_eq_norm,←map_sub,norm_restrictedTriangularEquiv,dist_eq_norm]
  have hi : Isometry b.symm := Isometry.of_dist_eq fun y z => by
    rw [←hb.dist_eq (b.symm y) (b.symm z),b.apply_symm_apply,b.apply_symm_apply]
  have hg : b x ∈ J.comap b.symm.toRingEquiv.toRingHom := by
    change b.symm (b x) ∈ J
    rwa [b.symm_apply_apply]
  have hm : TauCeti.PowerSeries.IsMulDistinguished 1 s (restrictedOptionEquiv (b x)).val :=
    TauCeti.PowerSeries.isMulDistinguished_iff_isUnit.mpr ⟨hd,hu⟩
  obtain ⟨hfin,f,hf,hs,hmem,hr⟩ := distinguished _ hg hm
  exact ⟨b.symm,hi,hb,hfin,f,hf,hmem,by rwa [hs]⟩

/-- The form used by the polynomial descent argument. -/
theorem change (J : Ideal T) (hJ : J ≠ ⊥) :
    ∃ e : T ≃ₐ[K] T, Isometry e ∧ Isometry e.symm ∧
      Module.Finite S (T ⧸ J.comap e.toRingEquiv.toRingHom) ∧
      ∃ f : T, f ∈ J.comap e.toRingEquiv.toRingHom ∧
        f ∈ Algebra.adjoin S ({var K σ} : Set T) ∧
        ∀ u : T, ∃ a ∈ Algebra.adjoin S ({var K σ} : Set T), f ∣ u - a := by
  obtain ⟨e,he,he',hfin,f,-,hf,hr⟩ := change_monic J hJ
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨e,he,he',hfin,_,hf,⟨f,rfl⟩,fun u => ?_⟩
  obtain ⟨a,-,ha⟩ := hr u
  exact ⟨_,⟨a,rfl⟩,ha⟩

end LocalPerfectoid.ScottishBook.IndWeier32
