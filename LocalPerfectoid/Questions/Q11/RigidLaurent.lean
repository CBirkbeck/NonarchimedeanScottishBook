module

public import LocalPerfectoid.Questions.Q11.RigidNorm

/-! # Laurent domains on semilinear tests

Termwise semilinear pullback respects the Laurent equations. Thus every
nonempty Laurent domain on a target yields a classical point on its original
domain over the smaller field, even when the point itself does not descend.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti TauCeti.MvPowerSeries CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {r s : ℕ} {A : Aff K} {B : Aff L}

abbrev laurent (f : Fin r → A) (g : Fin s → A) : Aff K :=
  of (LaurentFraction.isAffinoidAlgebra A.aff f g)

def toLaurent (f : Fin r → A) (g : Fin s → A) : A →ₐ[K] laurent f g :=
  IsScalarTower.toAlgHom K A (LaurentFraction f g)

theorem toLaurent_subdomain (f : Fin r → A) (g : Fin s → A) :
    IsAffinoidSubdomainMap (toLaurent f g) (laurentDomain K f g) :=
  LaurentFraction.isAffinoidSubdomainMap A.aff

theorem Across.laurent_map (α : Across A B) (f : Fin r → A) (g : Fin s → A) :
    ∃ δ : Across (laurent f g) (laurent (α.hom ∘ f) (α.hom ∘ g)),
      ∀ a, δ.hom (toLaurent f g a) = toLaurent (α.hom ∘ f) (α.hom ∘ g) (α.hom a) := by
  have he : (laurentFractionIdeal f g).map (restrictedMapOfContinuous α.cont) =
      laurentFractionIdeal (α.hom ∘ f) (α.hom ∘ g) := by
    simp only [laurentFractionIdeal_def, Ideal.map_sup, Ideal.map_span, ← Set.range_comp,
      Function.comp_def, map_sub, map_mul, map_one, restrictedMapOfContinuous_algebraMap,
      restrictedMapOfContinuous_X]
  let m := Ideal.quotientMap (laurentFractionIdeal (α.hom ∘ f) (α.hom ∘ g))
    (restrictedMapOfContinuous α.cont) (Ideal.map_le_iff_le_comap.mp he.le)
  have hm (a : A) : m (toLaurent f g a) = toLaurent (α.hom ∘ f) (α.hom ∘ g) (α.hom a) := by
    change m (algebraMap A (LaurentFraction f g) a) =
      algebraMap B (LaurentFraction (α.hom ∘ f) (α.hom ∘ g)) (α.hom a)
    unfold m LaurentFraction
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk,
      restrictedMapOfContinuous_algebraMap, Ideal.Quotient.mk_algebraMap]
  have hc : Continuous m := continuous_coinduced_dom.mpr
    (continuous_quotient_mk'.comp (continuous_restrictedMapOfContinuous α.cont))
  refine ⟨⟨m, (into_quot B.aff.isRestricted_subring _).comp
    (hc.comp (from_quot A.aff.isRestricted_subring _)), ?_⟩, hm⟩
  intro c
  rw [← (toLaurent f g).commutes]
  exact (hm _).trans ((congrArg (toLaurent (α.hom ∘ f) (α.hom ∘ g)) (α.scalar c)).trans
    ((toLaurent (α.hom ∘ f) (α.hom ∘ g)).commutes _))

theorem Across.laurent_nonempty (α : Across A B) (f : Fin r → A) (g : Fin s → A)
    (h : (laurentDomain L (α.hom ∘ f) (α.hom ∘ g)).Nonempty) :
    (laurentDomain K f g).Nonempty := by
  obtain ⟨δ, _⟩ := α.laurent_map f g
  have := ((toLaurent_subdomain _ _).nonempty_iff_nontrivial B.aff).mp h
  exact ((toLaurent_subdomain f g).nonempty_iff_nontrivial A.aff).mpr
    δ.hom.domain_nontrivial

end ScottishEleven.Rigid
end

/-! # Stability of finite Laurent covers under semilinear affinoid maps

A point outside a finite Laurent cover would satisfy finitely many strict
inequalities. Take separately chosen powers and use a scalar of norm
strictly between zero and one to fit a closed Laurent domain in their
intersection. Its nonemptiness descends, contradicting the cover.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {r s : ℕ} {A : Aff K} {B : Aff L} (α : Across A B)

theorem Across.point_scalar (x : MaximalSpectrum B) (c : K) (a : A) (m : ℕ) :
    pointNorm L x (α.hom (c • a ^ m)) = ‖c‖ * pointNorm L x (α.hom a) ^ m := by
  rw [Algebra.smul_def, map_mul, map_pow, α.scalar, B.aff.pointNorm_mul, pointNorm_algebraMap,
    norm_algebraMap', x.pointNorm_pow]

theorem Across.avoid (x : MaximalSpectrum B) (f : Fin r → A) (g : Fin s → A)
    (hx : x ∉ laurentDomain L (α.hom ∘ f) (α.hom ∘ g)) :
    ∃ a b : A, pointNorm L x (α.hom a) ≤ 1 ∧ 1 ≤ pointNorm L x (α.hom b) ∧
      ∀ y : MaximalSpectrum A, pointNorm K y a ≤ 1 → 1 ≤ pointNorm K y b →
        y ∉ laurentDomain K f g := by
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt K one_pos
  rw [mem_laurentDomain] at hx
  by_cases h : ∀ i, pointNorm L x (α.hom (f i)) ≤ 1
  · obtain ⟨j, hj⟩ := not_forall.mp (fun h' ↦ hx ⟨h, h'⟩)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc (lt_of_not_ge hj)
    refine ⟨c⁻¹ • g j ^ m, 1, ?_, by simp, fun y ha _ hy ↦ ?_⟩
    · rw [α.point_scalar, norm_inv, inv_mul_le_iff₀ hc, mul_one]
      exact hm.le
    · rw [y.pointNorm_smul, norm_inv, y.pointNorm_pow, inv_mul_le_iff₀ hc, mul_one] at ha
      exact hc'.not_ge ((one_le_pow₀ ((mem_laurentDomain.mp hy).2 j)).trans ha)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖c‖⁻¹) (lt_of_not_ge hi)
    refine ⟨0, c • f i ^ m, by simp, ?_, fun y _ hb hy ↦ ?_⟩
    · rw [α.point_scalar, mul_comm ‖c‖, ← inv_le_iff_one_le_mul₀ hc]
      exact hm.le
    · rw [y.pointNorm_smul, y.pointNorm_pow] at hb
      have h' := pow_le_one₀ (pointNorm_nonneg _) ((mem_laurentDomain.mp hy).1 i) (n := m)
      exact hc'.not_ge (hb.trans (mul_le_of_le_one_right hc.le h'))

theorem Across.cover {n : ℕ} {r s : Fin n → ℕ}
    (f : ∀ i, Fin (r i) → A) (g : ∀ i, Fin (s i) → A)
    (hc : ∀ y, ∃ i, y ∈ laurentDomain K (f i) (g i)) :
    ∀ x, ∃ i, x ∈ laurentDomain L (α.hom ∘ f i) (α.hom ∘ g i) := by
  intro x
  by_contra! h
  choose a b ha hb he using fun i ↦ α.avoid x (f i) (g i) (h i)
  obtain ⟨y, hy⟩ := α.laurent_nonempty a b ⟨x, mem_laurentDomain.mpr ⟨ha, hb⟩⟩
  obtain ⟨i, hi⟩ := hc y
  exact he i y ((mem_laurentDomain.mp hy).1 i) ((mem_laurentDomain.mp hy).2 i) hi

end ScottishEleven.Rigid
end
