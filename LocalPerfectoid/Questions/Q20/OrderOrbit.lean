module
public import LocalPerfectoid.Questions.Q20.OrderRoots

/-! # A faithful integral splitting algebra with a transitive action on geometric fibres -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Polynomial Function

variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D] {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

theorem map_factor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {x : Fin n → R} {F : R[X]} (h : F = ∏ i, (X - C (x i))) :
    F.map f = ∏ i, (X - C (f (x i))) := by
  rw [h, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

private lemma permute {x : Fin n → D} {F : A[X]}
    (h : F.map (algebraMap A D) = ∏ i, (X - C (x i))) :
    F.map (algebraMap A (G → D)) =
      ∏ i, (X - C (fun σ : G ↦ x (σ i))) := by
  ext m σ
  let r := Pi.evalRingHom (fun _ : G ↦ D) σ
  have he : (F.map (algebraMap A (G → D))).map r =
      (∏ i, (X - C (fun τ : G ↦ x (τ i)))).map r := by
    rw [Polynomial.map_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact h.trans (Equiv.prod_comp σ (fun i ↦ X - C (x i))).symm
  have he' := congrArg (fun P : D[X] ↦ P.coeff m) he
  simp only [coeff_map] at he'
  rw [coeff_map]
  exact he'

private lemma adjoin_factor {x : Fin n → D} {F : A[X]}
    (h : F.map (algebraMap A D) = ∏ i, (X - C (x i))) :
    let R := Algebra.adjoin A (Set.range x)
    let y : Fin n → R := fun i ↦ ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
    F.map (algebraMap A R) = ∏ i, (X - C (y i)) := by
  intro R y
  apply Polynomial.map_injective R.val.toRingHom (show Injective R.val from Subtype.val_injective)
  rw [Polynomial.map_map, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  exact h

private lemma adjoin_ext {P : Type} [CommRing P] {x : Fin n → D}
    (f g : Algebra.adjoin A (Set.range x) →+* P)
    (h : f.comp (algebraMap A _) = g.comp (algebraMap A _))
    (hx : ∀ i, f ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩ =
      g ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩) : f = g := by
  let R := Algebra.adjoin A (Set.range x)
  let := (g.comp (algebraMap A R)).toAlgebra
  let u : R →ₐ[A] P := { f with commutes' := fun a ↦ DFunLike.congr_fun h a }
  let v : R →ₐ[A] P := { g with commutes' := fun _ ↦ rfl }
  have huv : u = v := by
    apply AlgHom.ext_of_eq_adjoin (show R = Algebra.adjoin A (Set.range x) from rfl)
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact congrArg AlgHom.toRingHom huv

/-- The group moves roots with their multiplicities. No freeness on
individual geometric fibres is required. -/
theorem orbit {F : A[X]} (hF : F.Monic) (hi : Injective (algebraMap A D))
    (x : Fin n → D) (hx : F.map (algebraMap A D) = ∏ i, (X - C (x i))) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.IsIntegral A R)
      (y : Fin n → R) (u : G → R →ₐ[A] R),
      Injective (algebraMap A R) ∧
      F.map (algebraMap A R) = ∏ i, (X - C (y i)) ∧
      (∀ z, u 1 z = z) ∧ (∀ s t z, u (s * t) z = u s (u t z)) ∧
      (∀ s i, u s (y i) = y (s i)) ∧
      ∀ (K : Type) [Field K] (f g : R →+* K),
        f.comp (algebraMap A R) = g.comp (algebraMap A R) →
        ∃ s : G, ∀ z, f z = g (u s z) := by
  let P := G → D
  let r : Fin n → P := fun i s ↦ x (s i)
  let R := Algebra.adjoin A (Set.range r)
  let y : Fin n → R := fun i ↦ ⟨r i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have hr : F.map (algebraMap A P) = ∏ i, (X - C (r i)) := permute hx
  have hy : F.map (algebraMap A R) = ∏ i, (X - C (y i)) := adjoin_factor hr
  have hint : Algebra.IsIntegral A R := by
    apply Algebra.IsIntegral.adjoin
    rintro _ ⟨i, rfl⟩
    refine ⟨F, hF, ?_⟩
    rw [← eval_map, hr, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let v : G → P →ₐ[A] P := fun s ↦ AlgHom.pi (fun t ↦
    Pi.evalAlgHom A (fun _ : G ↦ D) (t * s))
  have hv (s : G) (i : Fin n) : v s (r i) = r (s i) := rfl
  have hm (s : G) : R ≤ R.comap (v s) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change v s (r i) ∈ R
    rw [hv]
    exact (y _).property
  let u : G → R →ₐ[A] R := fun s ↦ ((v s).comp R.val).codRestrict R (fun z ↦ hm s z.property)
  have hu (s : G) (i : Fin n) : u s (y i) = y (s i) := Subtype.ext (hv s i)
  refine ⟨R, inferInstance, inferInstance, hint, y, u, ?_, hy, ?_, ?_, hu, ?_⟩
  · exact fun a b h ↦ hi (congrArg (fun z : R ↦ z.val 1) h)
  · intro z
    apply Subtype.ext
    funext s
    change z.val (s * 1) = z.val s
    rw [mul_one]
  · intro s t z
    apply Subtype.ext
    funext w
    change z.val (w * (s * t)) = z.val (w * s * t)
    rw [mul_assoc]
  · intro K _ f g he
    have hh := map_factor f hy
    rw [Polynomial.map_map, he, ← Polynomial.map_map, map_factor g hy] at hh
    obtain ⟨s, hs⟩ := reorder (fun i ↦ f (y i)) (fun i ↦ g (y i)) hh.symm
    refine ⟨s, fun z ↦ DFunLike.congr_fun (show f = g.comp (u s).toRingHom from ?_) z⟩
    apply adjoin_ext (x := r)
    · rw [RingHom.comp_assoc, show (u s).toRingHom.comp (algebraMap A R) = algebraMap A R
        from RingHom.ext (u s).commutes]
      exact he
    · intro i
      change f (y i) = g (u s (y i))
      rw [hu, hs]

end ScottishTwenty.Ordered
end
