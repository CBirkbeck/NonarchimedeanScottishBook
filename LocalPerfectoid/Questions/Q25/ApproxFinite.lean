module

public import LocalPerfectoid.Questions.Q25.ApproxHeight
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.FrobeniusRoot
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map

/-! # Finiteness of Frobenius on equal-characteristic affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries Filter Topology
open _root_.MvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectRing K p] (e n : ℕ)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem continuous_root : Continuous (iterateFrobeniusEquiv K p e).symm := by
  let z := (iterateFrobeniusEquiv K p e).symm
  apply continuous_of_continuousAt_zero z
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ (p ^ e), pow_pos hε _, fun x hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  rw [map_zero, dist_zero_right]
  by_contra! h
  apply hx.not_ge
  have hx' : (z x) ^ (p ^ e) = x := (iterateFrobeniusEquiv K p e).apply_symm_apply x
  have he := pow_le_pow_left₀ hε.le h (p ^ e)
  rwa [← norm_pow, hx'] at he

local notation "T" => Disc.Tate (Fin n) K

omit [CompleteSpace K] in
theorem tate_expansion [CharP (Disc.Tate (Fin n) K) p]
    (hr : ∀ i : Fin n, (fun _ ↦ (1 : ℝ)) i ^ (p ^ e) = (fun _ ↦ (1 : ℝ)) i) :
    ∃ g : T →+* T, (iterateFrobenius T p e).comp g =
      (restrictedExpand (R := K) (p ^ e) (pow_ne_zero e hp.out.ne_zero) hr).toRingHom := by
  let g : T →+* T := restrictedMapOfContinuous
    (φ := (iterateFrobeniusEquiv K p e).symm.toRingHom) (continuous_root p e)
  have hne := pow_ne_zero e hp.out.ne_zero
  have he : (iterateFrobenius T p e).comp g =
      (restrictedExpand (R := K) (p ^ e) hne hr).toRingHom := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change ((↑(g x ^ (p ^ e)) : MvPowerSeries (Fin n) K)) =
      (↑(restrictedExpand (R := K) _ hne hr x) : MvPowerSeries (Fin n) K)
    have hroot : (iterateFrobenius K p e).comp (iterateFrobeniusEquiv K p e).symm.toRingHom =
        RingHom.id K := RingHom.ext fun a ↦ (iterateFrobeniusEquiv K p e).apply_symm_apply a
    rw [SubmonoidClass.coe_pow]
    have hg : (g x : MvPowerSeries (Fin n) K) =
        MvPowerSeries.map (iterateFrobeniusEquiv K p e).symm.toRingHom x :=
      coe_restrictedMapOfContinuous (φ := (iterateFrobeniusEquiv K p e).symm.toRingHom)
        (continuous_root p e) x
    have ht := coe_restrictedExpand (R := K) (p ^ e) hne hr x
    rw [hg, ht,
      ← MvPowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero _ e,
      ← MvPowerSeries.map_expand, MvPowerSeries.map_map, hroot, MvPowerSeries.map_id]
    rfl
  exact ⟨g, he⟩

omit [CompleteSpace K] in
theorem tate_finite [CharP (Disc.Tate (Fin n) K) p] : (iterateFrobenius T p e).Finite := by
  let r := fun _ : Fin n ↦ (1 : ℝ)
  have : ∀ i, Fact (0 < r i) := fun _ ↦ ⟨zero_lt_one⟩
  have hr (i : Fin n) : r i ^ (p ^ e) = r i := one_pow _
  have hne := pow_ne_zero e hp.out.ne_zero
  obtain ⟨g, he⟩ := tate_expansion (K := K) p e n hr
  apply RingHom.Finite.of_comp_finite (f := g)
  rw [he]
  exact restrictedExpand_finite hne hr

omit [CompleteSpace K] in
theorem finite {A : Type} [CommRing A] [Algebra K A] [CharP A p]
    (hA : IsAffinoidAlgebra K A) : (iterateFrobenius A p e).Finite := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  have : CharP (Disc.Tate (Fin n) K) p := charP_of_injective_ringHom
    (algebraMap K (Disc.Tate (Fin n) K)).injective p
  have h : (iterateFrobenius A p e).comp π.toRingHom =
      π.toRingHom.comp (iterateFrobenius (Disc.Tate (Fin n) K) p e) :=
    RingHom.ext fun x ↦ (map_pow π x _).symm
  apply RingHom.Finite.of_comp_finite (f := π.toRingHom)
  rw [h]
  exact (RingHom.Finite.of_surjective π.toRingHom hπ).comp (tate_finite p e n)

end ScottishTwentyFive.Eventual.EqualChar
end
