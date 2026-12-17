module

public import LocalPerfectoid.Questions.Q16.PerfPresentation

/-! # Changing topology for an effective diamond atlas

Sheafify the raw quotient of a fine atlas for the coarser topology.
The resulting sheaf is again a diamond, has exactly the original relation
and maps injectively to the original sheaf. The map is locally surjective
for the finer topology. The comparison applies to the full sites.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory Opposite Site

variable {p : ℕ} [Fact p.Prime] {J K : GrothendieckTopology (Aff p)}

theorem topology_mono (h : J ≤ K) : topology J ≤ topology K :=
  fun _ _ hS U g ↦ h U (hS U g)

namespace Atlas
variable (h : J ≤ K) (Y : Sheaf (topology K) (Type 1))
    {ι : Type} (U : ι → Aff p) (v : ∀ i, Sections Y (U i))

abbrev coarse (J : GrothendieckTopology (Aff p)) :=
  (sheaf (topology J)).obj (rawQuotient Y U v)

abbrev forget : Sheaf (topology J) (Type 1) :=
  ⟨Y.obj, Presheaf.IsSheaf.of_le (topology_mono h) Y.property⟩

def lift : coarse Y U v J ⟶ forget h Y :=
  ⟨sheafifyLift _ (toTarget Y U v) (Presheaf.IsSheaf.of_le (topology_mono h) Y.property)⟩

theorem injective_lift (T : (Space p)ᵒᵖ) :
    Function.Injective ((lift h Y U v).hom.app T) := by
  suffices Sheaf.IsLocallyInjective (lift h Y U v) from
    (Sheaf.isLocallyInjective_iff_injective _).mp this T
  change Presheaf.IsLocallyInjective (topology J)
    (sheafifyLift _ (toTarget Y U v) (Presheaf.IsSheaf.of_le (topology_mono h) Y.property))
  rw [← Presheaf.comp_isLocallyInjective_iff _ (toSheafify (topology J) (rawQuotient Y U v)),
    toSheafify_sheafifyLift]
  exact Presheaf.isLocallyInjective_of_injective _ _ (injective Y U v)

def chart (J : GrothendieckTopology (Aff p)) (i : ι) : Sections (coarse Y U v J) (U i) :=
  (toSheafify (topology J) (rawQuotient Y U v)).app _
    (Quotient.mk (rel Y U v _) ⟨i, 𝟙 _⟩)

theorem lift_unit (T : (Space p)ᵒᵖ) (x : (rawQuotient Y U v).obj T) :
    (lift h Y U v).hom.app T ((toSheafify (topology J) (rawQuotient Y U v)).app T x) =
      (toTarget Y U v).app T x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_sheafifyLift (topology J) (toTarget Y U v)
      (Presheaf.IsSheaf.of_le (topology_mono h) Y.property)) T) x

theorem lift_chart (i : ι) :
    (lift h Y U v).hom.app _ (chart Y U v J i) = v i := by
  refine (lift_unit h Y U v _ (Quotient.mk (rel Y U v _) ⟨i, 𝟙 _⟩)).trans ?_
  change Y.obj.map (𝟙 _).op (v i) = _
  rw [op_id, Y.obj.map_id]
  rfl

theorem lift_map {Z : Space p} (i : ι) (a : Z ⟶ (affine p).obj (U i)) :
    (lift h Y U v).hom.app (op Z)
      ((coarse Y U v J).obj.map a.op (chart Y U v J i)) = Y.obj.map a.op (v i) := by
  refine ((lift h Y U v).hom.naturality_apply a.op (chart Y U v J i)).trans ?_
  exact congrArg (Y.obj.map a.op) (lift_chart h Y U v i)

include h in
theorem chart_covers :
    Covers (coarse Y U v J) U (chart Y U v J) := by
  intro T z
  refine ⟨_, Presheaf.imageSieve_mem _ (toSheafify (topology J) (rawQuotient Y U v)) z, ?_⟩
  rintro Z k ⟨x, hx⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    refine ⟨x.down.1, x.down.2, hx.symm.trans ?_⟩
    apply injective_lift h Y U v (op Z)
    exact (lift_unit h Y U v (op Z) (Quotient.mk _ x)).trans
      (lift_map h Y U v x.down.1 x.down.2).symm

include h in
theorem agree_chart (i j : ι) (Z : Space p) (a : Z.adic ⟶ (U i).space)
    (b : Z.adic ⟶ (U j).space) :
    Agree (coarse Y U v J) (chart Y U v J i) (chart Y U v J j) Z a b ↔
      Agree Y (v i) (v j) Z a b := by
  unfold Agree
  rw [← (injective_lift h Y U v (op Z)).eq_iff, lift_map, lift_map]

include h in
theorem diamond (hr : ∀ i j, AtlasPair Y (v i) (v j)) : Diamond (coarse Y U v J) := by
  refine ⟨ι, U, chart Y U v J, chart_covers h Y U v, ?_⟩
  intro i j
  obtain ⟨R, s, t, hs, ht, hr₁, hr₂⟩ := hr i j
  exact ⟨R, s, t, hs, ht, fun Z g ↦ (agree_chart h Y U v i j Z _ _).mpr (hr₁ Z g),
    fun Z a b he ↦ hr₂ Z a b ((agree_chart h Y U v i j Z a b).mp he)⟩

theorem lift_surjective (hc : Covers Y U v) :
    Presheaf.IsLocallySurjective (topology K) (lift h Y U v).hom := by
  constructor
  intro T z
  obtain ⟨S, hS, H⟩ := hc T z
  refine (topology K).superset_covering ?_ hS
  intro Z k hk
  obtain ⟨i, a, ha⟩ := H Z k hk
  exact ⟨(coarse Y U v J).obj.map a.op (chart Y U v J i),
    (lift_map h Y U v i a).trans ha.symm⟩

end Atlas

/-- A diamond on the full v-site has a pro-étale diamond subpresheaf
whose inclusion is a local bijection on the v-site. -/
theorem pro_model (Y : Sheaf (topology (vTopology p)) (Type 1)) (hy : Diamond Y) :
    ∃ (X : Sheaf (topology (proTopology p)) (Type 1)) (f : X.obj ⟶ Y.obj),
      Diamond X ∧ (∀ T, Function.Injective (f.app T)) ∧
        Presheaf.IsLocallySurjective (topology (vTopology p)) f := by
  obtain ⟨ι, U, v, hc, hr⟩ := hy
  exact ⟨Atlas.coarse Y U v _, (Atlas.lift (pro_le_v p) Y U v).hom,
    Atlas.diamond (pro_le_v p) Y U v hr, Atlas.injective_lift (pro_le_v p) Y U v,
    Atlas.lift_surjective (pro_le_v p) Y U v hc⟩

/-- A subpresheaf locally equal to the target transfers the same atlas
from the coarser topology to the finer one. -/
theorem diamond_of_model (h : J ≤ K) (X : Sheaf (topology J) (Type 1))
    (Y : Sheaf (topology K) (Type 1)) (f : X.obj ⟶ Y.obj) (hx : Diamond X)
    (hi : ∀ T, Function.Injective (f.app T))
    (hf : Presheaf.IsLocallySurjective (topology K) f) : Diamond Y := by
  obtain ⟨ι, U, u, hc, hr⟩ := hx
  let v : ∀ i, Sections Y (U i) := fun i ↦ f.app _ (u i)
  have agree (i j : ι) (Z : Space p) (a : Z.adic ⟶ (U i).space) (b : Z.adic ⟶ (U j).space) :
      Agree X (u i) (u j) Z a b ↔ Agree Y (v i) (v j) Z a b := by
    unfold Agree v
    rw [← (hi (op Z)).eq_iff, f.naturality_apply, f.naturality_apply]
  refine ⟨ι, U, v, ?_, ?_⟩
  · intro T z
    let S : Sieve T :=
      { arrows := fun Z k ↦ ∃ i, ∃ a : Z ⟶ (affine p).obj (U i),
          Y.obj.map k.op z = Y.obj.map a.op (v i)
        downward_closed := by
          rintro Z W k ⟨i, a, ha⟩ g
          refine ⟨i, g ≫ a, ?_⟩
          rw [op_comp, op_comp, Y.obj.map_comp, Y.obj.map_comp,
            ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha] }
    refine ⟨S, ?_, fun _ _ hk ↦ hk⟩
    apply (topology K).transitive (Presheaf.imageSieve_mem (topology K) f z)
    rintro Z k ⟨x, hx⟩
    obtain ⟨D, hD, H⟩ := hc Z x
    refine (topology K).superset_covering ?_ (topology_mono h Z hD)
    intro W g hg
    obtain ⟨i, a, ha⟩ := H W g hg
    refine ⟨i, a, ?_⟩
    rw [op_comp, Y.obj.map_comp, ConcreteCategory.comp_apply, ← hx,
      ← f.naturality_apply, ha, f.naturality_apply]
  · intro i j
    obtain ⟨R, s, t, hs, ht, r₁, r₂⟩ := hr i j
    exact ⟨R, s, t, hs, ht, fun Z g ↦ (agree i j Z _ _).mp (r₁ Z g),
      fun Z a b he ↦ r₂ Z a b ((agree i j Z a b).mpr he)⟩

theorem diamond_iff_pro_model (Y : Sheaf (topology (vTopology p)) (Type 1)) :
    Diamond Y ↔ ∃ (X : Sheaf (topology (proTopology p)) (Type 1)) (f : X.obj ⟶ Y.obj),
      Diamond X ∧ (∀ T, Function.Injective (f.app T)) ∧
        Presheaf.IsLocallySurjective (topology (vTopology p)) f :=
  ⟨pro_model Y, fun ⟨X, f, hx, hi, hf⟩ ↦ diamond_of_model (pro_le_v p) X Y f hx hi hf⟩

/-- Once the pro-étale diamond model is a v-sheaf, it represents
exactly the original presheaf, including all sections on all tests. -/
theorem comparison_of_descent
    (hd : ∀ X : Sheaf (topology (proTopology p)) (Type 1), Diamond X →
      Presheaf.IsSheaf (topology (vTopology p)) X.obj)
    (Y : Sheaf (topology (vTopology p)) (Type 1)) :
    Diamond Y ↔ Diamond (Atlas.forget (pro_le_v p) Y) := by
  constructor
  · intro hy
    obtain ⟨X, f, hx, hi, hf⟩ := pro_model Y hy
    let Z : Sheaf (topology (vTopology p)) (Type 1) := ⟨X.obj, hd X hx⟩
    let g : Z ⟶ Y := ⟨f⟩
    have : IsIso g := (Sheaf.isLocallyBijective_iff_isIso g).mp
      ⟨Presheaf.isLocallyInjective_of_injective _ f hi, hf⟩
    apply diamond_of_model le_rfl X _ f hx hi
    apply Presheaf.isLocallySurjective_of_surjective
    intro T z
    exact ⟨(inv g).hom.app T z, ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun k : Y ⟶ Y ↦ k.hom) (IsIso.inv_hom_id g)) T) z⟩
  · intro hy
    exact diamond_of_model (pro_le_v p) (Atlas.forget (pro_le_v p) Y) Y (𝟙 Y.obj)
      hy (fun _ ↦ Function.injective_id) (by infer_instance)

end ScottishSixteen.Support.Perf.Space
end
