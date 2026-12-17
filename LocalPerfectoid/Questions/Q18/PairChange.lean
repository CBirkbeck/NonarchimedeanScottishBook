module

public import LocalPerfectoid.Questions.Q18.RationalPushout
public import LocalPerfectoid.Questions.Q18.Descend
public import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
public import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale

/-! # Base change of finite étale pairs is algebraic -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TensorProduct

section Iso

variable {A B : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {S : Pair A} {T : Pair B} {u : S.Hom T} {v : T.Hom S}

theorem pair_iso (h : v.comp u = Pair.Hom.id S) (h' : u.comp v = Pair.Hom.id T) :
    u.IsFiniteEtale ∧ Function.Bijective u.toRingHom := by
  have hv : Function.LeftInverse v.toRingHom u.toRingHom := fun x ↦ by
    simpa only [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.comp_apply,
      RingHom.id_apply]
      using DFunLike.congr_fun (congrArg Pair.Hom.toRingHom h) x
  have hu : Function.LeftInverse u.toRingHom v.toRingHom := fun x ↦ by
    simpa only [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.comp_apply,
      RingHom.id_apply]
      using DFunLike.congr_fun (congrArg Pair.Hom.toRingHom h') x
  refine ⟨Pair.Hom.IsFiniteEtale.of_comp
    (RingHom.Etale.of_bijective ⟨hu.injective, hv.surjective⟩) ?_,
    ⟨hv.injective, hu.surjective⟩⟩
  rw [h']
  exact Pair.Hom.isFiniteEtale_id _

end Iso

variable {A B C D : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsHuberRing D] [T2Space D]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}
  {r : S.Hom T} {g : S.Hom U} {i : T.Hom W} {s : U.Hom W}

/-- A completed pushout along a finite étale pair is algebraic and finite étale.
The comparison respects both structure maps, including the plus rings. -/
theorem pair_change [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D]
    [IsScalarTower A B D] (hr : r.toRingHom = algebraMap A B)
    (hg : g.toRingHom = algebraMap A C) (hi : i.toRingHom = algebraMap B D)
    (H : IsCompletedPushout r g i s) (h : g.IsFiniteEtale) :
    i.IsFiniteEtale ∧ ∃ e : B ⊗[A] C ≃ₐ[B] D, ∀ x, e (1 ⊗ₜ[A] x) = s.toRingHom x := by
  have : Module.Finite A C := RingHom.finite_algebraMap.mp (hg ▸ h.finite)
  have : Algebra.Etale A C := RingHom.etale_algebraMap.mp (hg ▸ h.etale)
  let _ := moduleTopology B (B ⊗[A] C)
  have : IsModuleTopology B (B ⊗[A] C) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] C)
  let _ := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] C)
  have : IsUniformAddGroup (B ⊗[A] C) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (B ⊗[A] C) := IsTateRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := ScottishNine.Laurent.complete_tensor (A := A) (D := B) C
  let E := T.finiteAlgebra (B ⊗[A] C)
  let a : T.Hom E := Pair.finiteAlgebra.algebraHom T _
  have ha : a.toRingHom = algebraMap B (B ⊗[A] C) :=
    Pair.finiteAlgebra.algebraHom_toRingHom _ _
  have heta : a.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
  let ι : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  obtain ⟨b, hb⟩ := h.exists_hom (a.comp r) ι.toRingHom (by
    rw [hg, Pair.Hom.toRingHom_comp, ha, hr, ← IsScalarTower.algebraMap_eq A B (B ⊗[A] C)]
    exact RingHom.ext ι.commutes)
  have hab : a.comp r = b.comp g := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hb, hg, ha, hr,
      ← IsScalarTower.algebraMap_eq A B (B ⊗[A] C)]
    exact (RingHom.ext ι.commutes).symm
  obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ := H.existsUnique_desc _ E a b hab
  have hs : s.toRingHom.comp (algebraMap A C) = algebraMap A D := by
    have hc := congrArg Pair.Hom.toRingHom H.condition
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hg, hi, hr,
      ← IsScalarTower.algebraMap_eq A B D] at hc
    exact hc.symm
  let σ : C →ₐ[A] D := { s.toRingHom with commutes' := fun x ↦ DFunLike.congr_fun hs x }
  let τ := extension B σ
  obtain ⟨u, hu⟩ := heta.exists_hom i τ.toRingHom (by
    rw [ha, hi]
    exact RingHom.ext τ.commutes)
  have hu₁ : u.comp a = i := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hu, ha, hi]
    exact RingHom.ext τ.commutes
  have hu₂ : u.comp b = s := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hu, hb]
    exact RingHom.ext fun x ↦ (extension_tmul σ (1 : B) x).trans (one_smul B _)
  have huv : u.comp v = Pair.Hom.id W := by
    apply H.hom_ext
    · rw [Pair.Hom.comp_assoc, hv₁, hu₁, Pair.Hom.id_comp]
    · rw [Pair.Hom.comp_assoc, hv₂, hu₂, Pair.Hom.id_comp]
  have hvu : v.comp u = Pair.Hom.id E := by
    let t := (v.comp u).toRingHom
    have ht₁ : t.comp (algebraMap B (B ⊗[A] C)) = algebraMap B (B ⊗[A] C) := by
      have h' : (v.comp u).comp a = a := by rw [Pair.Hom.comp_assoc, hu₁, hv₁]
      rw [← ha]
      exact (Pair.Hom.toRingHom_comp _ _).symm.trans (congrArg Pair.Hom.toRingHom h')
    have ht₂ : t.comp ι.toRingHom = ι.toRingHom := by
      have h' : (v.comp u).comp b = b := by rw [Pair.Hom.comp_assoc, hu₂, hv₂]
      rw [← hb]
      exact (Pair.Hom.toRingHom_comp _ _).symm.trans (congrArg Pair.Hom.toRingHom h')
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_id]
    refine RingHom.ext fun z ↦ ?_
    change t z = z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have hx : t (x ⊗ₜ[A] (1 : C)) = _ := DFunLike.congr_fun ht₁ x
      have hy : t ((1 : B) ⊗ₜ[A] y) = _ := DFunLike.congr_fun ht₂ y
      have hxy : (x ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] y) = x ⊗ₜ[A] y := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [← hxy, map_mul, hx, hy]
      rfl
    | add x y hx hy => rw [map_add, hx, hy]
  obtain ⟨huet, hbij⟩ := pair_iso hvu huv
  rw [hu] at hbij
  refine ⟨hu₁ ▸ huet.comp heta, AlgEquiv.ofBijective τ hbij, fun x ↦ ?_⟩
  exact (extension_tmul σ (1 : B) x).trans (one_smul B _)

end ScottishEighteen.Patch
end
