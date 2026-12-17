module
public import LocalPerfectoid.Questions.Q20.PerfectoidRoots
public import LocalPerfectoid.Questions.Q20.RadicalSwan
public import LocalPerfectoid.Questions.Q20.TupleLift
public import LocalPerfectoid.Questions.Q20.VerticalTuple

/-! # Perfect reduction of arbitrary integral Swan algebras

For each element separately one can evaluate equivariant collision
tuples at that element. Transport a pth root from the tuple algebra
modulo the radical of p. No topology on the target algebra or bound on
the number of its generators is needed.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] {B : Type} [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B]

include A

/-- Lift a pth root modulo the radical of p inside an integral Swan algebra. -/
theorem vertical_power (hs : SwanSeminormal B) (x : B) :
    ∃ y : B, y^p-x ∈ (Ideal.span {(p:B)}).radical := by
  rcases subsingleton_or_nontrivial B with h|h
  · exact ⟨0,by rw [Subsingleton.elim ((0:B)^p-x) 0];exact Ideal.zero_mem _⟩
  have hx : IsIntegral A x := Algebra.IsIntegral.isIntegral x
  obtain ⟨P,_,_,_,_,_,_,_,_,_,G,_,_,_,_,_,_,Λ,_,_,_,t,hi,ht,hr,j,hj⟩ :=
    perfectoid_roots p (minpoly A x) (minpoly.monic hx) (minpoly.natDegree_pos hx)
  obtain ⟨e,he⟩ := tuple_lift G hi (Descent.perfect_residue p) (minpoly A x) t ht hr
    ⟨j,hj⟩ hs x (minpoly.aeval A x)
  obtain ⟨y,hy⟩ := vertical_tuple p (radical_swan p) ht (rootsTuple A G t ht)
  have hm := Ideal.map_radical_le e.toRingHom (Ideal.mem_map_of_mem _ hy)
  rw [Ideal.map_span,Set.image_singleton,map_natCast,map_sub,map_pow,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,he] at hm
  refine ⟨e y,?_⟩
  rw [← neg_sub]
  exact Submodule.neg_mem _ hm

/-- The reduced characteristic-p fibre is perfect, also when it is the zero ring. -/
theorem vertical_perfect (hs : SwanSeminormal B) :
    PerfectRing (B ⧸ (Ideal.span {(p:B)}).radical) p := by
  let I := (Ideal.span {(p:B)}).radical
  let φ := Ideal.Quotient.mk I
  rcases subsingleton_or_nontrivial (B ⧸ I) with h|h
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩
  have : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast φ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.mem_span_singleton_self _)))
  have : IsReduced (B ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical _)
  apply PerfectRing.ofSurjective (B ⧸ I) p
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := vertical_power p (A := A) hs x
  exact ⟨φ y,by rw [frobenius_def,←map_pow];exact Ideal.Quotient.eq.mpr hy⟩

end ScottishTwenty.Ordinary
end
