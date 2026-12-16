module
public import LocalPerfectoid.Questions.Q20.MinorInduction
public import LocalPerfectoid.Questions.Q20.TraceEtale
public import LocalPerfectoid.Questions.Q20.RadicalQuotient

/-! # Removing one trace minor on the actual perfectoid closed quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


open scoped Classical

variable (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G] [Fintype G] (ι : Type)

/-- Use the rank calculation on the open stratum, then remove its
distinguished minor on the closed radical quotient. -/
theorem remove_minor (h : Step p) {r : ℕ}
    (s : Finset (Labels ι r)) (z : Labels ι r) (ih : ListCase p G ι r s) :
    ListCase p G ι r (insert z s) := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi t ht b hb hl hm
  let d := cut p G t b z
  let I := (Ideal.span {d}).radical.closure
  have hd : d ∈ I := subset_closure (show d ∈ (Ideal.span {d}).radical from
    Ideal.le_radical (Ideal.subset_span (Set.mem_singleton d)))
  let q := Ideal.Quotient.mk I
  have : IsClosed (I : Set A) := isClosed_closure
  let : UniformSpace (A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (A ⧸ I) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (A ⧸ I) := QuotientAddGroup.completeSpace_right A I.toAddSubgroup
  have : IsPerfectoidTateRing p (A ⧸ I) := perfectoid_radical_quotient p (Ideal.span {d})
  obtain ⟨D,_,_,_,_,_,_,_,hD,j,hj,he,hc,ker⟩ :=
    reduced_quotient G hi I (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p)
  have het (S : Type) [CommRing S] [Algebra A S] (hu : IsUnit (algebraMap A S d)) :
      Algebra.Etale S (S ⊗[A] B) :=
    etale_of_minor G t ht b hb z.1 z.2 p (fun u v ↦ hl (u,v)) S hu
  apply h A B G hi d (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) het D j hj hc ker
  obtain ⟨t',ht'⟩ := trace G hD
  have hcomp (x) : t' (j x) = q (t x) := (trace_map G q j hc he hD ht ht' x).symm
  apply ih (A ⧸ I) D hD t' ht' (j ∘ b) (span_map q j hc hj hb)
  · intro e
    rw [cut_map p G t b t' q j hcomp,hl,map_zero]
  · intro e hen
    rw [cut_map p G t b t' q j hcomp]
    by_cases h' : e = z
    · subst e
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hd
    · rw [hm e (by simp [h',hen]),map_zero]

end ScottishTwenty.Shell
end
