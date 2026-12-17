module
public import LocalPerfectoid.Questions.Q20.KummerDescent
public import LocalPerfectoid.Questions.Q20.CycloGenerator
public import LocalPerfectoid.Questions.Q20.Reverse

/-! # Descent of a radical presentation along the prime cyclotomic algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (hu : IsUnit (p : A))
local notation "E" => Ext p A
local notation "D" => Ext p B
local notation "j" => algebraMap B (D)
attribute [local instance] baseAlgebra

variable [Nontrivial A] [Nontrivial B] [UniformSpace (Ext p A)] [IsUniformAddGroup (Ext p A)]
    [IsTopologicalRing (Ext p A)] [IsTateRing (Ext p A)] [CompleteSpace (Ext p A)]
    [T2Space (Ext p A)] [IsPerfectoidTateRing p (Ext p A)]

omit [Nontrivial A] [IsUniformAddGroup (Ext p A)] [CompleteSpace (Ext p A)]
  [T2Space (Ext p A)] [IsPerfectoidTateRing p (Ext p A)] in
include hu in
theorem from_extension (he : (plus A (D)).toSubring = (plus (E) (D)).toSubring)
    [Algebra.IsIntegral (E) (D)] {e : powerBoundedSubring (E)} {he' : IsPseudoUniformizer (e : E)}
    (h : PerfectoidCompletion (D) e p he')
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  apply descend_completion p hu _ w v hw hv hd
  change ∀ x : (plus A (D)).toSubring, ∃ y : (plus A (D)).toSubring,
    (p : (plus A (D)).toSubring) ∣ x - y ^ p
  rw [he]
  have hu' : IsUnit (p : D) := by rw [← map_natCast (algebraMap A (D))]; exact hu.map _
  exact Envelope.reflect_plus h (p : plus (E) (D)) (by
    change IsUnit ((plus (E) (D)).val (p : plus (E) (D)))
    rw [map_natCast]
    exact hu') dvd_rfl

include hu in
theorem via_radical (he : (plus A (D)).toSubring = (plus (E) (D)).toSubring)
    (hs : SwanSeminormal B) (b : B) (h : Surjective (aeval (R := A) b))
    {a : A} (hb : b ^ p = algebraMap A B a)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  let := baseTower (A := A) (B := B) p
  let := finite p B
  have : Algebra.IsIntegral A (D) := Algebra.IsIntegral.trans B
  have : Algebra.IsIntegral (E) (D) := Algebra.IsIntegral.tower_top A
  have : Nontrivial (E) := (injective p A).nontrivial
  have hu' : IsUnit (p : E) := by rw [← map_natCast (algebraMap A (E))]; exact hu.map _
  have hu'' : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  have hr := isUnit_of_dvd_unit (dvd p A) hu'
  have hh : (j b) ^ p = algebraMap (E) (D) (algebraMap A (E) a) := by
    rw [← map_pow, hb, ← IsScalarTower.algebraMap_apply A B, ← IsScalarTower.algebraMap_apply A (E)]
  obtain ⟨e, he'⟩ := exists_parameter (E)
  exact from_extension hu he
    (Envelope.radical_monogenic (pow p A) hr hu' (swan p hu'' hs)
      _ (baseGenerator p b h) hh e he') w hw

end ScottishTwenty.Cyclo
end
