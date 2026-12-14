module

public import LocalPerfectoid.Questions.Q11.ElevenAtlas

@[expose] public section

/-!
# Problem 11. Separatedness of the glued atlas

We verify the closed diagonal criterion chart by chart. The product of two
affinoids is represented by the coproduct of their affinoid algebras over K.
The induced map from this coproduct to the coordinate ring of the overlap is
surjective. In fact it suffices to quotient by its kernel and apply the
universal property of the overlap.
-/

open TauCeti

namespace ScottishEleven

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B T : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing T] [Algebra K T] {d : ℕ}

/-- Universal property of the product on classical affinoid spaces. -/
def AffinoidProduct (i : A →ₐ[K] T) (j : B →ₐ[K] T) : Prop :=
  IsAffinoidAlgebra K T ∧ ∀ (E : Type u) [CommRing E] [Algebra K E], IsAffinoidAlgebra K E →
    ∀ (a : A →ₐ[K] E) (b : B →ₐ[K] E),
    ∃! δ : T →ₐ[K] E, δ.comp i = a ∧ δ.comp j = b

theorem exists_product (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra K P)
      (i : A →ₐ[K] P) (j : B →ₐ[K] P), AffinoidProduct i j := by
  obtain ⟨m,α,hα⟩ := (isAffinoidAlgebra_iff K A).mp hA
  obtain ⟨n,β,hβ⟩ := (isAffinoidAlgebra_iff K B).mp hB
  let e := Ideal.quotientKerAlgEquivOfSurjective hα
  let e' := Ideal.quotientKerAlgEquivOfSurjective hβ
  let I := RingHom.ker α.toRingHom
  let J := RingHom.ker β.toRingHom
  let l := AffinoidPushout.inl I J
  let r := AffinoidPushout.inr I J
  refine ⟨AffinoidPushout I J, inferInstance, inferInstance,
    l.comp e.symm.toAlgHom, r.comp e'.symm.toAlgHom,
    AffinoidPushout.isAffinoidAlgebra I J isAffinoidAlgebra_self, ?_⟩
  intro E _ _ hE a b
  obtain ⟨δ,⟨hl,hr⟩,hu⟩ := AffinoidPushout.existsUnique_algHom isAffinoidAlgebra_self hE
    (a.comp e.toAlgHom) (b.comp e'.toAlgHom) fun c ↦ by rw [AlgHom.commutes, AlgHom.commutes]
  refine ⟨δ, ⟨AlgHom.ext fun x ↦ ?_, AlgHom.ext fun y ↦ ?_⟩,
    fun δ' ⟨hl',hr'⟩ ↦ hu δ' ⟨fun x ↦ ?_,fun y ↦ ?_⟩⟩
  · exact (hl (e.symm x)).trans (congrArg a (e.apply_symm_apply x))
  · exact (hr (e'.symm y)).trans (congrArg b (e'.apply_symm_apply y))
  · exact (congrArg (fun z ↦ δ' (l z)) (e.symm_apply_apply x).symm).trans
      (AlgHom.congr_fun hl' (e x))
  · exact (congrArg (fun z ↦ δ' (r z)) (e'.symm_apply_apply y).symm).trans
      (AlgHom.congr_fun hr' (e' y))

/-- The diagonal of an affinoid is closed. -/
theorem affinoid_separated (hA : IsAffinoidAlgebra K A) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra K P) (i j : A →ₐ[K] P)
      (δ : P →ₐ[K] A), AffinoidProduct i j ∧ δ.comp i = AlgHom.id K A ∧
      δ.comp j = AlgHom.id K A ∧ Function.Surjective δ := by
  obtain ⟨P,_,_,i,j,h⟩ := exists_product hA hA
  obtain ⟨δ,⟨hl,hr⟩,-⟩ := h.2 A hA (AlgHom.id K A) (AlgHom.id K A)
  exact ⟨P,inferInstance,inferInstance,i,j,δ,h,hl,hr,fun x ↦ ⟨i x,AlgHom.congr_fun hl x⟩⟩


namespace Chart

variable (C E : Chart K d)

/-- On each product of charts the diagonal is the full overlap, and the
morphism from its product algebra to the overlap algebra is surjective. -/
def ClosedDiagonal : Prop :=
  ∃ (P : Type u) (_ : CommRing P) (_ : Algebra K P)
    (i : C.Ring →ₐ[K] P) (j : E.Ring →ₐ[K] P)
    (δ : P →ₐ[K] (C.inter E).Ring), AffinoidProduct i j ∧
    (δ.comp i).comp C.inclusion = (C.inter E).inclusion ∧
    (δ.comp j).comp E.inclusion = (C.inter E).inclusion ∧ Function.Surjective δ

theorem closedDiagonal : C.ClosedDiagonal E := by
  obtain ⟨P,_,_,i,j,hP⟩ := exists_product C.subdomain.isAffinoidAlgebra
    E.subdomain.isAffinoidAlgebra
  have h := C.subdomain_inter E
  have hR := h.isAffinoidAlgebra
  obtain ⟨a,ha,-⟩ := C.subdomain.existsUnique_algHom hR (C.inter E).inclusion
    (h.range_maximalSpectrumComap_subset.trans Set.inter_subset_left)
  obtain ⟨b,hb,-⟩ := E.subdomain.existsUnique_algHom hR (C.inter E).inclusion
    (h.range_maximalSpectrumComap_subset.trans Set.inter_subset_right)
  obtain ⟨δ,⟨hi,hj⟩,-⟩ := hP.2 _ hR a b
  refine ⟨P,inferInstance,inferInstance,i,j,δ,hP,by rw [hi,ha],by rw [hj,hb],?_⟩
  let I := RingHom.ker δ.toRingHom
  let q := Ideal.Quotient.mkₐ K I
  let e : P ⧸ I →ₐ[K] (C.inter E).Ring := Ideal.kerLiftAlg δ
  have hq : e.comp q = δ := AlgHom.ext fun x ↦ Ideal.kerLiftAlg_mk δ x
  have hQ := hP.1.quotient I
  have he : (q.comp i).comp C.inclusion = (q.comp j).comp E.inclusion := by
    apply (AlgHom.cancel_left (Ideal.kerLiftAlg_injective δ)).mp
    change e.comp _ = e.comp _
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc e q, hq, hi, ha,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc e q, hq, hj, hb]
  obtain ⟨γ,hγ,-⟩ := overlap C E hQ (q.comp i) (q.comp j) he
  have hid : e.comp γ = AlgHom.id K (C.inter E).Ring := by
    apply h.algHom_ext hR
    rw [AlgHom.comp_assoc,hγ,← AlgHom.comp_assoc,← AlgHom.comp_assoc e q,hq,hi,ha]
    rfl
  intro x
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (γ x)
  exact ⟨z,(Ideal.kerLiftAlg_mk δ z).symm.trans
    ((congrArg e hz).trans (AlgHom.congr_fun hid x))⟩

end Chart

/-- The diagonal criterion for a space glued along full intersections. -/
def Separated (C : ℕ → Chart K d) : Prop :=
  ∀ i j, (C i).ClosedDiagonal (C j)

theorem separated (C : ℕ → Chart K d) : Separated C :=
  fun i j ↦ (C i).closedDiagonal (C j)

end ScottishEleven
