module
public import LocalPerfectoid.Questions.Q20.UnramifiedPresentation
public import LocalPerfectoid.Questions.Q20.Necessary
public import LocalPerfectoid.Questions.Q20.ContentEtale
public import TauCeti.RingTheory.Unramified.Fiber

/-! # An algebraic criterion for the ordinary completion of a finite algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1600000

variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (B : Type) [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [Algebra A B] [Module.Finite A B] [IsModuleTopology A B]

lemma presented_nilpotents (h : Presented p B)
    (hn : ∀ x : B, IsNilpotent x → x ∈ closure ({0} : Set B)) :
    IsPerfectoidTateRing p (Completion B) := by
  obtain ⟨P,_,_,_,_,_,_,_,_,f,hf⟩ := h
  apply (quotient_iff f hf p).mpr
  have he : (RingHom.ker f).radical.closure = (RingHom.ker f).closure := by
    apply SetLike.coe_injective
    rw [Ideal.coe_closure,Ideal.coe_closure]
    refine le_antisymm (closure_minimal ?_ isClosed_closure)
      (closure_mono (Ideal.le_radical (I := RingHom.ker f)))
    rintro x ⟨m,hm⟩
    have hx := hn (f x) ⟨m,by rw [←map_pow];exact hm⟩
    have hx' : x ∈ f ⁻¹' closure ({0} : Set B) := hx
    rw [hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous] at hx'
    exact hx'
  rw [←he]
  exact ((perfectoid_lattice p P).closed (RingHom.ker f)).2

/-- This tests the original finite algebra even if it is nonreduced and
the finite module topology is non-Hausdorff. -/
theorem completion_iff : IsPerfectoidTateRing p (Completion B) ↔
    Algebra.FormallyUnramified A B ∧ (∀ x : B, IsNilpotent x → x ∈ closure ({0} : Set B)) := by
  constructor
  · intro h
    have : IsReduced (Completion B) := IsPerfectoidTateRing.isReduced p
    refine ⟨unramified_of_completion p A B,fun x hx ↦ ?_⟩
    rw [(Completion.isUniformInducing_coe B).isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton,closure_singleton]
    exact (IsReduced.eq_zero _ (hx.map (Completion.coeRingHom : B →+* Completion B))).trans
      Completion.coe_zero.symm
  · rintro ⟨hu,hn⟩
    exact presented_nilpotents p B (unramified_presentation p (A:=A)) hn

/-- Reduced finite algebras need only the algebraic condition. -/
theorem reduced_iff [IsReduced B] :
    IsPerfectoidTateRing p (Completion B) ↔ Algebra.FormallyUnramified A B := by
  rw [completion_iff p A B]
  exact and_iff_left (fun x hx ↦ subset_closure (Set.mem_singleton_iff.mpr (IsReduced.eq_zero x hx)))

private theorem fiber_unramified {K R : Type} [Field K] [PerfectField K] [CommRing R]
    [Algebra K R] [Module.Finite K R] [IsReduced R] : Algebra.FormallyUnramified K R := by
  have : IsArtinianRing R := .of_finite K R
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
  have : Algebra.Etale K R := (Algebra.Etale.iff_exists_algEquiv_prod K R).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi R).restrictScalars K,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  infer_instance

/-- The criterion on every scheme-theoretic fibre, including nonclosed primes. -/
theorem fibers_iff [IsReduced B] :
    IsPerfectoidTateRing p (Completion B) ↔
    ∀ (q : Ideal A) [q.IsPrime], IsReduced (q.Fiber B) := by
  rw [reduced_iff p A B]
  constructor
  · intro hu q _
    exact Algebra.FormallyUnramified.isReduced_of_field q.ResidueField _
  · intro hr
    apply Algebra.FormallyUnramified.of_formallyUnramified_fiber
    intro q hq
    have := Descent.perfect_residue p q
    have := hr q
    exact fiber_unramified

theorem swan_completion_iff (hs : SwanSeminormal B) :
    IsPerfectoidTateRing p (Completion B) ↔ Algebra.FormallyUnramified A B := by
  have := reduced_of_swan hs
  exact reduced_iff p A B

end ScottishTwenty.Ordinary
end
