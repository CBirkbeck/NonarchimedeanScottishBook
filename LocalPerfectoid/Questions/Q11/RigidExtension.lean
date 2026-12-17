module

public import LocalPerfectoid.Questions.Q11.RigidLocal
public import LocalPerfectoid.Questions.Q11.RigidUnit

/-! # Universal extension of scalars of the pasted spaces

The linear extension of the ambient polydisc maps the source sheaf into
the enlarged atlas. Agreement on charts and on the represented pullbacks
gives the universal property for maps to every rigid space over L.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {A : Aff K} {B : Aff L} {d : ℕ} (C : ℕ → Chart K d)

variable (L) in
abbrev moved := fun i ↦ (C i).baseChange L

abbrev discUnit (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (d : ℕ) := (disc_represents (K := K) (d := d) L).unit

theorem evaluation (α : Across A B) (x : Disc K d →ₐ[K] A) (a : Disc K d) :
    (show Disc L d →ₐ[L] B from (discUnit K L d).app α x) (Chart.coeffMap L a) =
      α.hom (x a) :=
  congrArg (fun f ↦ f.hom a) ((disc_represents (K := K) (d := d) L).factors α x)

theorem lifts_change (α : Across A B) (x : (family C).obj A) :
    Lifts (moved L C) ((discUnit K L d).app α x.val) := by
  obtain ⟨N, hN⟩ := finite_tests C α x
  let φ : Disc L d →ₐ[L] B := (discUnit K L d).app α x.val
  refine (lifts_iff B.aff).mpr ⟨N, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := hN z
  refine ⟨i, Nat.le_of_lt_succ i.isLt, (pull_inequalities ((C i).baseChange L) φ z).mpr ?_⟩
  have h (a : Disc K d) : φ (Chart.coeffMap L a) = α.hom (x.val a) := evaluation α x.val a
  simpa only [Chart.baseChange, mem_laurentDomain, Function.comp_apply, h] using hi

variable (L)

def familyUnit : Relative (family C) (family (moved L C)) where
  app α x := ⟨_, lifts_change C α x⟩
  pre α a x := Subtype.ext ((discUnit K L d).pre α a x.val)
  post α b x := Subtype.ext ((discUnit K L d).post α b x.val)

theorem unit_chart (i : ℕ) :
    (familyUnit L C).app (chartChange L (C i)) (localChart C i) =
      localChart (moved L C) i := by
  refine Subtype.ext ?_
  have h := (disc_represents (K := K) (d := d) L)
  exact ((h _ ((chartChange L (C i)).pre (D := disc K d) (C i).inclusion)).choose_spec.2
    ((C i).baseChange L).inclusion (Across.ext fun a ↦ ((C i).extend_inclusion L a).symm)).symm

theorem unit_inter (D E : Chart K d) (J : Chart L d) (he : (D.inter E).baseChange L = J)
    (u : (D.baseChange L).Ring →ₐ[L] J.Ring) (v : (E.baseChange L).Ring →ₐ[L] J.Ring)
    (hu : u.comp (D.baseChange L).inclusion = J.inclusion)
    (hv : v.comp (E.baseChange L).inclusion = J.inclusion) :
    ∃ δ : Across (coord (D.inter E)) (coord J),
      (chartChange L D).post (E := coord J) u =
        δ.pre (D := coord D) (left D E) ∧
      (chartChange L E).post (E := coord J) v =
        δ.pre (D := coord E) (right D E) := by
  subst J
  refine ⟨chartChange L (D.inter E), Across.ext fun a ↦ ?_, Across.ext fun a ↦ ?_⟩
  · exact DFunLike.congr_fun (D.extend_natural (D.inter E) L _ u (left_comp D E) hu).symm a
  · exact DFunLike.congr_fun (E.extend_natural (D.inter E) L _ v (right_comp D E) hv).symm a

theorem family_universal :
    ExtendsScalars (X := pasted C) (Y := pasted (moved L C)) (familyUnit L C) := by
  refine (atlas C).universal (atlas (moved L C)) (test_cover L C) (familyUnit L C)
    (fun i ↦ chartChange L (C i)) (fun i ↦ chart_represents L (C i)) (unit_chart L C) ?_
  intro i j
  exact unit_inter L (C i) (C j) _ ((C i).baseChange_inter L (C j)) _ _
    (left_comp _ _) (right_comp _ _)

def extendedSource : Extended K L :=
  ⟨pasted C, pasted (moved L C), familyUnit L C, family_universal L C⟩

def extendedDisc (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (d : ℕ) : Extended K L := (disc_represents (K := K) (d := d) L).extension

def inclusion : extendedSource L C ⟶ extendedDisc K L d := incl C

theorem scalarExtension_inclusion :
    Extended.scalarExtension.map (inclusion L C) = morphism (moved L C) :=
  Extended.extend_unique (inclusion L C) (incl (moved L C)) rfl

instance : (Extended.forget (K := K) (L := L)).Faithful where
  map_injective := fun h ↦ h

instance : (Extended.forget (K := K) (L := L)).Full where
  map_surjective f := ⟨f, rfl⟩

end ScottishEleven.Rigid
end

@[expose] public section
noncomputable section
namespace ScottishEleven

open Rigid CategoryTheory

/-- A separated rigid open immersion whose scalar extension is not an
open immersion. The extension functor is defined on all morphisms of the
underlying rigid spaces and characterized by an absolute mapping property
against arbitrary rigid targets over the larger field. -/
theorem problem11_rigid :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (X Y : Extended K L) (f : X ⟶ Y),
      X.source.Separated ∧ Y.source.Separated ∧
      Space.IsOpenImmersion (Extended.forget.map f) ∧
      X.target.Separated ∧ Y.target.Separated ∧
      ¬ Space.IsOpenImmersion (Extended.scalarExtension.map f) := by
  obtain ⟨K, _, _, _, L, _, _, _, _, C, _, _, h, _, _, _, h'⟩ := problem11
  refine ⟨K, inferInstance, inferInstance, inferInstance, L, inferInstance, inferInstance,
    inferInstance, inferInstance, extendedSource L C, extendedDisc K L 2, inclusion L C,
    separated_pasted C, separated_sp _, (open_iff C).mpr h,
    separated_pasted (moved L C), separated_sp _, ?_⟩
  rw [scalarExtension_inclusion]
  exact fun he ↦ h' ((open_iff _).mp he)

end ScottishEleven
end
