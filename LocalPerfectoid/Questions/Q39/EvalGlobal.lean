module
public import LocalPerfectoid.Questions.Q39.Principal

/-! # Evaluation of the canonical isomorphism on sections -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry TauCeti.Huber
open scoped Classical
universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R} {i : Model π}

set_option maxHeartbeats 650000

private theorem transport_sections (n : ℕ) (U V : Opens (Fibre i)) (e : U = V)
    (s : sections n U) (y : V) :
    ((eqToIso (congrArg (fun W : Opens (Fibre i) ↦ CommRingCat.of (sections n W)) e)).hom s).val y =
      s.val ⟨y.val,e.ge y.property⟩ := by
  subst V
  rfl

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B)) (d : i.I) {n : ℕ} (hn : n ≠ 0)

private theorem chartComparison_symm (a : C d) (p : PrimeSpectrum (Thick n d)) :
    ((chartComparison hπ ho d hn ⊤).symm
      ((StructureSheaf.globalSectionsIso (Thick n d)).hom (reduceChart n d a))).val
        (thickOpenEquiv hπ ho d hn ⊤ ⟨p, by simp⟩) =
      atMod n (thickChart_active hπ ho d hn p) a := by
  let E := chartComparison hπ ho d hn ⊤
  let b := (StructureSheaf.globalSectionsIso (Thick n d)).hom (reduceChart n d a)
  have h := E.apply_symm_apply b
  refine Eq.trans ?_ (thickStalk_reduce hπ ho d hn p a)
  apply (thickStalk hπ ho d hn p).symm_apply_eq.mp
  exact congrArg (fun z : (Spec.structureSheaf (Thick n d)).obj.obj (op ⊤) ↦
    z.val ⟨p,by simp⟩) h

theorem globalChartIso_eval (a : C d) (y : chartOpen d 1) :
    ((globalChartIso hπ ho d hn).hom (reduceChart n d a)).val y =
      quotient n y.val (eval ((mem_principal_one ..).mp y.property) a) := by
  let s := (chartComparison hπ ho d hn ⊤).symm
    ((StructureSheaf.globalSectionsIso (Thick n d)).hom (reduceChart n d a))
  refine (transport_sections n _ _ (thickOpen_top hπ ho d hn) s y).trans ?_
  obtain ⟨y,hy⟩ := y
  have hw : y ∈ thickOpen hπ ho d hn ⊤ := (thickOpen_top hπ ho d hn).ge hy
  obtain ⟨p,_,rfl⟩ := hw
  exact chartComparison_symm hπ ho d hn a p

end ScottishThirtyNine.Charts.Center.Fibre
end
