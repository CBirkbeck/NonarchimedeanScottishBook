module

public import LocalPerfectoid.Questions.Q32.IndEnv32
public import LocalPerfectoid.Questions.Q32.IndWeier32Base

/-!
# Restricting the lifting property to fewer variables

An endomorphism of the smaller Tate algebra acts on each coefficient of
a series in the extra variable. This preserves both bounds in the lifting
property, including the bound on the displacement from the identity.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Ind32

open MvPowerSeries TauCeti.MvPowerSeries IndWeier32 Filter Topology TauCeti.Huber

variable {K σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
local notation "S" => Disc K σ
local notation "T" => Disc K (Option σ)
local notation "Iter" => IsRestricted.subring (R := S) (fun _ : Unit => 1)

lemma extend_coefficients (φ : S →ₐ[K] S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    {r : ℝ} (hdisp : ∀ x, ‖x - φ x‖ ≤ r * ‖x‖) :
    ∃ Φ : T →ₐ[K] T, (∀ x, ‖Φ x‖ ≤ ‖x‖) ∧ (∀ x, ‖x - Φ x‖ ≤ r * ‖x‖) ∧
      ∀ x, Φ (inc K σ x) = inc K σ (φ x) := by
  have hbound : ∀ x, ‖φ.toRingHom x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact hφ x
  let E : T ≃+* Iter := (restrictedOptionEquiv (R := K) (c := fun _ : Option σ => 1)).toRingEquiv
  let F : Iter →+* Iter := restrictedMap φ.toRingHom hbound
  let G : T →+* T := E.symm.toRingHom.comp (F.comp E.toRingHom)
  have hE (x : S) : E (inc K σ x) = algebraMap S Iter x :=
    restrictedOptionEquiv_algebraMap (R := K) (c := fun _ : Option σ => 1) x
  have hG (y : T) : E (G y) = F (E y) :=
    E.apply_symm_apply _
  have hext (x : S) : G (inc K σ x) = inc K σ (φ x) := by
    apply E.injective
    rw [hG,hE,hE]
    exact restrictedMap_algebraMap φ.toRingHom hbound x
  have hcom (k : K) : G (algebraMap K T k) = algebraMap K T k := by
    rw [← (inc K σ).commutes k,hext,φ.commutes]
  let Φ : T →ₐ[K] T := { G with commutes' := hcom }
  have hnorm (x : T) : ‖E x‖ = ‖x‖ := norm_restrictedOptionEquiv x
  refine ⟨Φ,?_,?_,hext⟩
  · intro x
    change ‖G x‖ ≤ ‖x‖
    rw [← hnorm (G x),← hnorm x,hG]
    exact norm_restrictedMap_le_of_norm_le φ.toRingHom hbound hφ (E x)
  · intro x
    change ‖x - G x‖ ≤ r * ‖x‖
    rw [← hnorm (x - G x),← hnorm x,map_sub,hG]
    apply norm_le_mul_of_norm_coeff_le
    intro t
    change ‖coeff t ((E x).val - (restrictedMap φ.toRingHom hbound (E x)).val)‖ ≤ _
    rw [map_sub,coeff_restrictedMap]
    exact hdisp _

variable {U : Type} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsTateRing U]

/-- A lift on the full chart also lifts deformations of the coefficient algebra. -/
theorem Lift.lower {b : T →+* U} (h : Lift K b) :
    Lift K (b.comp (inc K σ).toRingHom) := by
  refine ⟨h.1.comp (isometry_inc K σ).continuous,?_⟩
  intro φ hφ hdisp
  choose Φ hΦ hΦdisp hext using fun d => extend_coefficients (φ d) (hφ d) (hdisp d)
  obtain ⟨π,ψ,ht,he⟩ := h.2 Φ hΦ hΦdisp
  refine ⟨π,ψ,?_,?_⟩
  · rwa [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes]
  · filter_upwards [he] with d hd x
    change ψ d (b (inc K σ x)) = b (inc K σ (φ d x))
    rw [hd,hext]

end LocalPerfectoid.ScottishBook.Ind32
