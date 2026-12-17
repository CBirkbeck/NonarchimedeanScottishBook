module

public import LocalPerfectoid.Questions.Q16.ProAtlas

/-! # Descent of the obstruction to the pro-étale site

A pro-étale presentation passes to a v-presentation when the map to
the associated v-sheaf is injective on sections. This can be checked
using just one epimorphic family, which need not present a diamond.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {A B : Aff p} {P : presheaf p}

def compare (P : presheaf p) : sheafify (proTopology p) P ⟶ sheafify (vTopology p) P :=
  sheafifyLift _ (toSheafify (vTopology p) P)
    (Presheaf.IsSheaf.of_le (pro_le_v p) ((sheaf (vTopology p)).obj P).property)

theorem to_compare :
    toSheafify (proTopology p) P ≫ compare P = toSheafify (vTopology p) P :=
  toSheafify_sheafifyLift _ _ _

def send (a : pRep p A ⟶ (sheaf (proTopology p)).obj P) :
    vRep p A ⟶ (sheaf (vTopology p)).obj P :=
  value.symm ((compare P).app (op A) (value a))

theorem value_send (a : pRep p A ⟶ (sheaf (proTopology p)).obj P) :
    value (send a) = (compare P).app (op A) (value a) := value.apply_symm_apply _

theorem send_comp (g : A ⟶ B) (a : pRep p B ⟶ (sheaf (proTopology p)).obj P) :
    send (pMap p g ≫ a) = vMap p g ≫ send a := by
  apply value.injective
  rw [value_send, value_comp, value_comp, value_send]
  exact (compare P).naturality_apply _ _

theorem send_map (u : rep A ⟶ P) :
    send (A := A) ((sheaf (proTopology p)).map u) = (sheaf (vTopology p)).map u := by
  apply value.injective
  rw [value_send]
  let x : (rep A).obj (op A) := ⟨𝟙 _⟩
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality (proTopology p) u) (op A)) x
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality (vTopology p) u) (op A)) x
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app
    (to_compare (P := P)) (op A)) (u.app (op A) x)
  exact (congrArg ((compare P).app (op A)) hp.symm).trans (he.trans hv)

variable {ι : Type} {T : ι → Aff p} (v : ∀ i, pRep p (T i) ⟶ (sheaf (proTopology p)).obj P)
    [EffectiveEpiFamily (fun i ↦ pRep p (T i)) v]

theorem send_covers : Covers T (fun i ↦ send (v i)) := by
  have : Presheaf.IsLocallySurjective (vTopology p) (compare P) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ to_compare
  have := Presheaf.isLocallySurjective_of_le (pro_le_v p) _ (locally_surjective v)
  intro X x
  obtain ⟨J, hJ, Z, q, hq, hc⟩ := Site.finite_of_mem (underlying p)
    (Presheaf.imageSieve_mem (vTopology p) (atlasMap v ≫ compare P) (U := op X) (value x))
  refine ⟨J, hJ, Z, q, ?_, hc⟩
  intro j
  obtain ⟨⟨i, ⟨t⟩⟩, ht⟩ := hq j
  refine ⟨i, t, value.injective ?_⟩
  rw [value_comp, ← send_comp, value_send]
  exact ht.symm

theorem send_injective
    (h : ∀ (X : Aff p) i j (a : X ⟶ T i) (b : X ⟶ T j),
      vMap p a ≫ send (v i) = vMap p b ≫ send (v j) →
      pMap p a ≫ v i = pMap p b ≫ v j) :
    Function.Injective (send (P := P) (A := A)) := by
  have := locally_surjective v
  intro x y e
  apply value.injective
  have hc := (proTopology p).intersection_covering
    (Presheaf.imageSieve_mem (proTopology p) (atlasMap v) (U := op A) (value x))
    (Presheaf.imageSieve_mem (proTopology p) (atlasMap v) (U := op A) (value y))
  apply (((sheaf (proTopology p)).obj P).property.isSheafFor _ hc).isSeparatedFor.ext
  rintro W f ⟨⟨⟨i, ⟨u⟩⟩, hu⟩, ⟨⟨j, ⟨w⟩⟩, hw⟩⟩
  rw [← value_comp, ← value_comp]
  have hu' : pMap p f ≫ x = pMap p u ≫ v i := by
    apply value.injective
    rw [value_comp]
    exact hu.symm
  have hw' : pMap p f ≫ y = pMap p w ≫ v j := by
    apply value.injective
    rw [value_comp]
    exact hw.symm
  rw [hu', hw']
  apply congrArg value
  apply h
  rw [← send_comp, ← send_comp, ← hu', ← hw', send_comp, send_comp, e]

omit [EffectiveEpiFamily (fun i ↦ pRep p (T i)) v]

theorem Diamond.to_v (h : Diamond ((sheaf (proTopology p)).obj P))
    (hi : ∀ A, Function.Injective (send (P := P) (A := A))) :
    Perf.Diamond ((sheaf (vTopology p)).obj P) := by
  obtain ⟨ι, T, u, hc, hk⟩ := h
  refine ⟨ι, T, fun i ↦ send (u i), send_covers u, ?_⟩
  intro i j
  obtain ⟨R, s, t, hs, ht, f, g⟩ := hk i j
  refine ⟨R, s, t, hs, ht, ?_, ?_⟩
  · intro X q
    rw [← send_comp, ← send_comp, f X q]
  · intro X a b he
    rw [← send_comp, ← send_comp] at he
    exact g X a b (hi _ he)

end ScottishSixteen.Support.Perf.Etale
end
