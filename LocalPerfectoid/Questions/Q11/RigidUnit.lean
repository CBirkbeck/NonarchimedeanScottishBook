module

public import LocalPerfectoid.Questions.Q11.RigidFunctor
public import LocalPerfectoid.Questions.Q11.RigidNorm
public import LocalPerfectoid.Questions.Q11.RigidSeparated

/-! # The relative Yoneda property of an affinoid base change -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {A : Aff K} {B : Aff L}

namespace Across.Represents

variable {e : Across A B} (h : e.Represents)

def unit : Relative (points A) (points B) where
  app {D E} α x := (h E (α.pre (D := A) x)).choose
  pre _ _ _ := rfl
  post {D E E'} α β x := by
    refine ((h E' ((α.post (E := E') β).pre (D := A) x)).choose_spec.2 _ ?_).symm
    have h' := (h E (α.pre (D := A) x)).choose_spec.1
    exact congrArg (fun f ↦ Across.post (E := E') f β) h'

theorem unit_id : h.unit.app e (𝟙 A) = 𝟙 B :=
  ((h B (e.pre (D := A) (𝟙 A))).choose_spec.2 (AlgHom.id L B) rfl).symm

theorem factors {D : Aff K} {E : Aff L} (α : Across D E) (x : (points A).obj D) :
    e.post (E := E) (h.unit.app α x) = α.pre (D := A) x :=
  (h E (α.pre (D := A) x)).choose_spec.1

theorem universal : ExtendsScalars (X := Sp A) (Y := Sp B) h.unit := by
  intro Z φ
  let y := φ.app e (𝟙 A)
  refine ⟨yon y,Relative.ext fun {D E} α x ↦ ?_,fun τ hτ ↦ yon_ext ?_⟩
  · change Z.presheaf.map (X := B) (Y := E) (h.unit.app α x) y = φ.app α x
    exact (φ.post e (E := E) (h.unit.app α x) (𝟙 A)).symm.trans
      ((congrArg (fun f ↦ φ.app f (𝟙 A)) (h.factors α x)).trans (φ.pre α (D := A) x (𝟙 A)))
  · have hh := congrArg (fun ψ ↦ ψ.app e (𝟙 A)) hτ
    change τ.app B (h.unit.app e _) = y at hh
    change τ.app B _ = Z.presheaf.map (𝟙 B) y
    rw [unit_id] at hh
    rw [map_id]
    exact hh

def extension : Extended K L := ⟨Sp A,Sp B,h.unit,h.universal⟩

end Across.Represents

variable (L) {d : ℕ}

def discChange (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (d : ℕ) : Across (disc K d) (disc L d) :=
  change (A := Disc K d) (B := Disc L d) isAffinoidAlgebra_tate isAffinoidAlgebra_tate
    (Chart.baseChange_disc L)

theorem disc_represents : (discChange K L d).Represents :=
  represents_change (A := Disc K d) (B := Disc L d)
    isAffinoidAlgebra_tate isAffinoidAlgebra_tate (Chart.baseChange_disc L)

set_option maxHeartbeats 1200000

def chartChange (C : Chart K d) : Across (coord C) (coord (C.baseChange L)) :=
  changeQuot (K := K) (L := L) (I := laurentFractionIdeal C.f C.g)
    (J := laurentFractionIdeal (C.baseChange L).f (C.baseChange L).g)
    ((isAffinoidAlgebra_tate (K := K) (σ := Fin d)).isRestricted_subring
    (τ := Fin (C.r + C.s))) ((isAffinoidAlgebra_tate (K := L) (σ := Fin d)).isRestricted_subring
    (τ := Fin (C.r + C.s))) (C.extend_isBaseChange L)

theorem chart_represents (C : Chart K d) : (chartChange L C).Represents :=
  represents_changeQuot (K := K) (L := L) (I := laurentFractionIdeal C.f C.g)
    (J := laurentFractionIdeal (C.baseChange L).f (C.baseChange L).g)
    ((isAffinoidAlgebra_tate (K := K) (σ := Fin d)).isRestricted_subring
    (τ := Fin (C.r + C.s))) ((isAffinoidAlgebra_tate (K := L) (σ := Fin d)).isRestricted_subring
    (τ := Fin (C.r + C.s))) (C.extend_isBaseChange L)

end ScottishEleven.Rigid
end
