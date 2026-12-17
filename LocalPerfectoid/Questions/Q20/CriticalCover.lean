module
public import LocalPerfectoid.Questions.Q20.TowerCover
public import LocalPerfectoid.Questions.Q20.IntegralTower
public import LocalPerfectoid.Questions.Q20.RadicalAny

/-! # Simultaneous radical adjunction in a complete perfectoid invariant cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function TauCeti TauCeti.Huber TauCeti.Perfectoid Solvable
open Solvable.Radical Topology
variable (p : ℕ) [hp : Fact p.Prime] {A I : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]
local notation "S" => powerBoundedSubring A

private lemma auxiliary {m : ℕ} (hm : 0 < m) (a : A)
    {B : Type} [CommRing B] [Algebra A B] (j : AdjoinRoot (X ^ m - C a) →ₐ[A] B)
    (hs : SwanSeminormal B) (h : Subintegral j.toRingHom) :
    ∃ D : TowerCover p A, ∃ t : D.R, t ^ m = algebraMap A D.R a := by
  have : NeZero m := ⟨hm.ne'⟩
  let _ := Fintype.ofFinite (Aff m)
  have hA : SwanSeminormal A := Laurent.perfectoid_swan (p := p)
  have : IsReduced A := reduced_of_swan hA
  have : IsReduced B := reduced_of_swan hs
  have hj : Injective (algebraMap A B) := by
    have hi : Injective (algebraMap A (AdjoinRoot (X ^ m - C a))) := by
      cases subsingleton_or_nontrivial A with
      | inl _ => exact fun _ _ _ ↦ Subsingleton.elim _ _
      | inr _ =>
        apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C a hm.ne')
        rw [degree_X_pow_sub_C hm]
        exact_mod_cast hm
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨n, hn⟩ := h.support (algebraMap A _ x) ((j.commutes x).trans hx)
    apply IsReduced.eq_zero
    exact ⟨n, hi (by rw [map_pow, hn, map_zero])⟩
  obtain ⟨R, _, _, _, z, hBR, hw, hz⟩ := characters_any m B
  let _ : Algebra A R := ((algebraMap B R).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let y := algebraMap B R (j (AdjoinRoot.root (X ^ m - C a)))
  have hy : y ^ m = algebraMap A R a := by
    unfold y
    rw [← map_pow, Tame.root_eq, ← IsScalarTower.algebraMap_apply]
  have hi : Injective (algebraMap A R) := hBR.comp hj
  let D := Algebra.adjoin A ({shifted z, rotated z y} : Set (Aff m → R))
  obtain ⟨act, hcomm, hInv⟩ := invariant_any z y hw hy hi hA (Descent.perfect_residue p) hz
  have hi' : Injective (algebraMap A D) :=
    fun _ _ h ↦ hi (congrArg (fun d : D ↦ d.val 1) h)
  let t : D := ⟨rotated z y, Algebra.subset_adjoin (by simp)⟩
  have ht : t ^ m = algebraMap A D a := Subtype.ext (rotated_pow z y hw hy)
  obtain ⟨E, ⟨f⟩⟩ := TowerCover.receive (p := p) (Aff m) hi'
  exact ⟨E, f t, by rw [← map_pow, ht, f.commutes]⟩

private lemma one {m : ℕ} (hm : 0 < m) (a : A) :
    ∃ D : TowerCover p A, ∃ t : D.R, t ^ m = algebraMap A D.R a := by
  let C₀ := AdjoinRoot (X ^ m - C a)
  let B := SwanObject.ring C₀
  let _ : Algebra A B := ((algebraMap C₀ B).comp (algebraMap A C₀)).toAlgebra
  have : IsScalarTower A C₀ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j := IsScalarTower.toAlgHom A C₀ B
  exact auxiliary p hm a (B := ↥B) j (SwanObject.swan C₀) (SwanObject.subintegral C₀)

theorem cover [Finite I] (m : I → ℕ) (hm : ∀ i, 0 < m i) (a : I → S) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
      IsEmbedding (algebraMap A P) ∧
      (∀ x : powerBoundedSubring P, IsIntegral (S) x.val) ∧
      ∃ t : I → powerBoundedSubring P, ∀ i, (t i).val ^ m i = algebraMap A P (a i).val := by
  classical
  choose D y hy using fun i ↦ one p (hm i) (a i).val
  obtain ⟨E, hE⟩ := TowerCover.collect D
  have := Algebra.IsInvariant.isIntegral A E.R E.G
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, ⟨ρ⟩⟩ := target_any (p := p) E.G E.inj
  let j (i) := ρ.comp (Classical.choice (hE i))
  have hj (i) : j i (y i) ^ m i = algebraMap A P (a i).val := by
    rw [← map_pow, hy, (j i).commutes]
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hi (i) : j i (y i) ∈ powerBoundedSubring P := by
    apply mem_powerBoundedSubring.mpr
    apply IsPowerBounded.of_pow (hm i).ne'
    rw [hj]
    exact IsPowerBounded.map_of_isPseudoUniformizer hw he.continuous.continuousAt
      (mem_powerBoundedSubring.mp (a i).property)
  exact ⟨E.G, _, inferInstance, P, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, inferInstance, inferInstance, inferInstance,
    he,
    integral_intermediate E.G he (show IsEmbedding (algebraMap P P) from IsEmbedding.id),
    fun i ↦ ⟨_, hi i⟩, hj⟩

end ScottishTwenty.Critical
end
