module
public import LocalPerfectoid.Questions.Q20.HorizontalLocal
public import LocalPerfectoid.Questions.Q20.PerfectoidRoots
public import LocalPerfectoid.Questions.Q20.RadicalIdempotent
public import LocalPerfectoid.Questions.Q20.RadicalSwan
public import LocalPerfectoid.Questions.Q20.TupleLift
public import LocalPerfectoid.Questions.Q20.HorizontalTuple

/-! # Horizontal fibres of integral Swan algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000

variable (p : ℕ) [Fact p.Prime]
  {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
  {B : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
  (hB : SwanSeminormal B) (q : Ideal A) [q.IsPrime]

include p hB

/-- The nilradical modulo qB is elementwise annihilated by positive
integers. No horizontal assumption is needed for this step. -/
theorem horizontal_torsion (b : B) (hb : b ∈ (q.map (algebraMap A B)).radical) :
    ∃ n : ℕ, 0 < n ∧ (n:B)*b ∈ q.map (algebraMap A B) := by
  obtain ⟨F,hF,hn,hb',hroots⟩ := horizontal_equation q b hb
  obtain ⟨P,_,_,_,_,_,_,_,_,_,G,_,_,_,_,_,_,Λ,_,_,_,t,hi,ht,hr,j,hj⟩ :=
    perfectoid_roots p F hF hn
  have : Algebra.IsIntegral A P := Algebra.IsInvariant.isIntegral A P G
  obtain ⟨e,he⟩ := tuple_lift G hi (Descent.perfect_residue p) F t ht hr ⟨j,hj⟩ hB b hb'
  obtain ⟨n,hn,hm⟩ := horizontal_tuple G (radical_idempotent p) (radical_swan p) hi q t ht
    (fun i ↦ hroots P _ (hr i))
  have h := Ideal.mem_map_of_mem e.toRingHom hm
  rw [Ideal.map_map,show e.toRingHom.comp (algebraMap A (tuples A G t)) =
      algebraMap A B from RingHom.ext e.commutes] at h
  refine ⟨n,hn,?_⟩
  change e _ ∈ _ at h
  rwa [map_mul,map_natCast,he] at h

/-- For a prime avoiding p, an element nilpotent modulo qB is zero
there after multiplication by a base element outside q. -/
theorem horizontal_mul (hp : (p:A) ∉ q) (b : B)
    (hb : b ∈ (q.map (algebraMap A B)).radical) :
    ∃ s : A, s ∉ q ∧ algebraMap A B s * b ∈ q.map (algebraMap A B) := by
  obtain ⟨n,hn,h⟩ := horizontal_torsion p hB q b hb
  exact ⟨n,horizontal_nat_notMem p q hp hn,by rw [map_natCast]; exact h⟩

/-- All algebraic fibres over primes avoiding p are reduced, including
for integral algebras without any finiteness or topology on B. -/
theorem horizontal_fiber (hp : (p:A) ∉ q) : IsReduced (q.Fiber B) :=
  fiber_reduced_of_mul q (horizontal_mul p hB q hp)

end ScottishTwenty.Ordinary
end
