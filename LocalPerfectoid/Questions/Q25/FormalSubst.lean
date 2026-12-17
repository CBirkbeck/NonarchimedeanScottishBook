module

public import LocalPerfectoid.Questions.Q25.FormalNil
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty

/-! # Testing the dynamical hypothesis by polynomial substitution -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    {n : ℕ} (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A) (k : ℕ)

local notation "T" => Disc.Tate (Fin n) K
local notation "T°" => powerBoundedSubring T
local notation "Φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "σ" => f.powerBoundedMap hA hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

/-- Lift a given iterate by the universal property, then compute its effect
on all reductions by ordinary polynomial substitution. -/
theorem subst (t : Fin n → powerBoundedSubring (Disc.Tate (Fin n) K))
    (ht : ∀ i, (σ ^ k) (Φ (Disc.coord (K := K) i)) = Φ (t i)) (x : T°) :
    ∃ y : T°, (σ ^ k) (Φ x) = Φ y ∧
      Disc.red y = MvPolynomial.aeval (fun i ↦ Disc.red (t i)) (Disc.red x) := by
  let g := f ^ k
  let hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  have := hT.isNoetherianRing
  have hb (i : Fin n) : IsPowerBounded (t i : T) := mem_powerBoundedSubring.mp (t i).property
  let u := restrictedLift (φ := algebraMap K T) (continuous_algebraMap K T) hb
  let v : ↥T →ₐ[K] T := { u with commutes' := restrictedLift_algebraMap _ _ }
  have hX (i : Fin n) : v (Disc.coord (K := K) i : T) = (t i : T) := by
    rw [Disc.coord_coe]
    exact restrictedLift_X _ _ _
  have he : (g.comp π).toRingHom = (π.comp v).toRingHom := by
    refine isRestricted_subring_ringHom_ext_of_continuous
      (hA.continuous_algHom (g.comp π)) (hA.continuous_algHom (π.comp v)) ?_ ?_
    · intro a
      exact ((g.comp π).commutes a).trans ((π.comp v).commutes a).symm
    · intro i
      have h := congrArg Subtype.val (ht i)
      rw [pb_pow, pow_apply, AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap, ← hX i,
        Disc.coord_coe] at h
      exact h
  let γ := v.powerBoundedMap hT hT
  have hC (c : 𝒪[K]) : γ (Disc.constant c) = Disc.constant c :=
    Subtype.ext (by unfold γ; rw [AlgHom.coe_powerBoundedMap, Disc.constant_coe, v.commutes])
  have hγ : (fun i ↦ γ (Disc.coord (K := K) i)) = t :=
    funext fun i ↦ Subtype.ext ((v.coe_powerBoundedMap hT hT (Disc.coord (K := K) i)).trans (hX i))
  refine ⟨γ x, Subtype.ext ?_, ?_⟩
  · unfold γ
    rw [pb_pow, pow_apply, AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap,
      AlgHom.coe_powerBoundedMap]
    exact DFunLike.congr_fun he (x : T)
  · rw [Disc.red_compat γ hC, Disc.reductionMap, ← hγ]

include hπ in
/-- For a coordinate lift of the iterate, the required condition is exactly
that substitution sends the radical of the initial ideal into that ideal. -/
theorem polynomial_iff (t : Fin n → powerBoundedSubring (Disc.Tate (Fin n) K))
    (ht : ∀ i, (σ ^ k) (Φ (Disc.coord (K := K) i)) = Φ (t i)) :
    Kills hA π f k ↔ ∀ P ∈ (initialIdeal π).radical,
      MvPolynomial.aeval (fun i ↦ Disc.red (t i)) P ∈ initialIdeal π := by
  constructor
  · intro hk P hP
    obtain ⟨x, rfl⟩ := Disc.red_surj P
    obtain ⟨m, hm⟩ := hP
    rw [← map_pow] at hm
    obtain ⟨z, hz, he⟩ := (mem_initialIdeal π _).mp hm
    have hnil : r (Φ x) = 0 := by
      let Z : T° := ⟨z, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hz.le)⟩
      have hZ : Φ Z = (Φ x) ^ m := by
        rw [← map_pow]
        exact Subtype.ext (by rw [AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap]; exact he)
      let hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
      have hrz : r (Φ Z) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mpr (by
            rw [AlgHom.coe_powerBoundedMap]
            exact (hT.supSeminorm_map_le hA π _).trans_lt
              ((hT.supSeminorm_le_norm _).trans_lt hz)))
      exact IsNilpotent.eq_zero ⟨m, by rw [← map_pow, ← hZ, hrz]⟩
    obtain ⟨y, hy, hy'⟩ := subst hA π f k t ht x
    obtain ⟨w, hw, hw'⟩ := hk x hnil
    rw [← hy', mem_initialIdeal]
    exact ⟨w, hw, (π.coe_powerBoundedMap _ hA w).symm.trans
      ((congrArg Subtype.val (hw'.symm.trans hy)).trans (π.coe_powerBoundedMap _ hA y))⟩
  · intro h x hx
    have hnil : IsTopologicallyNilpotent (π (x : T)) := by
      rw [← π.coe_powerBoundedMap isAffinoidAlgebra_tate hA]
      exact mem_topologicallyNilpotentIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    obtain ⟨y, hy, hy'⟩ := subst hA π f k t ht x
    have hr := h _ (image_nilpotent hA π hπ x hnil)
    rw [← hy', mem_initialIdeal] at hr
    obtain ⟨z, hz, he⟩ := hr
    refine ⟨⟨z, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hz.le)⟩, hz, hy.trans ?_⟩
    exact Subtype.ext
      (by rw [AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap]; exact he.symm)

end ScottishTwentyFive.Eventual.Formal
end
