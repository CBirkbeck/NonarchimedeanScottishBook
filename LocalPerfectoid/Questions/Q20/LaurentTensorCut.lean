module
public import LocalPerfectoid.Questions.Q20.LaurentTensor
public import LocalPerfectoid.Questions.Q20.LaurentExact

/-! # Exactness of a Laurent cut after changing coefficients -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TensorProduct OpenTensor ScottishNine.Laurent

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {A : Type} (B : Type) [CommRing A] [CommRing B] [Algebra A B]
    {D S T O : Type} [CommRing D] [CommRing S] [CommRing T] [CommRing O]
    [Algebra A D] [Algebra A S] [Algebra A T] [Algebra A O]

theorem OpenTensor.change_comp {φ : D →+* S} {ψ : S →+* O}
    (hφ : ∀ a, φ (algebraMap A D a) = algebraMap A S a)
    (hψ : ∀ a, ψ (algebraMap A S a) = algebraMap A O a) :
    (change A B ψ hψ).comp (change A B φ hφ) =
      change A B (ψ.comp φ) (fun a ↦ by rw [RingHom.comp_apply,hφ,hψ]) := by
  apply RingHom.ext
  intro x
  induction x with
  | tmul s b => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

variable [TopologicalSpace D] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace O]
    [IsTopologicalRing S] [IsTopologicalRing T] [IsTopologicalRing O]
    [IsTateRing S] [IsTateRing T] [IsTateRing O]

variable [UniformSpace (D ⊗[A] B)] [IsUniformAddGroup (D ⊗[A] B)] [IsTopologicalRing (D ⊗[A] B)] [IsTateRing (D ⊗[A] B)]
    [CompleteSpace (D ⊗[A] B)] [T2Space (D ⊗[A] B)] [IsModuleTopology D (D ⊗[A] B)] [IsUniform (D ⊗[A] B)]
    [UniformSpace (S ⊗[A] B)] [IsUniformAddGroup (S ⊗[A] B)] [IsTopologicalRing (S ⊗[A] B)] [IsTateRing (S ⊗[A] B)]
    [CompleteSpace (S ⊗[A] B)] [T2Space (S ⊗[A] B)] [IsModuleTopology S (S ⊗[A] B)]
    [UniformSpace (T ⊗[A] B)] [IsUniformAddGroup (T ⊗[A] B)] [IsTopologicalRing (T ⊗[A] B)] [IsTateRing (T ⊗[A] B)]
    [CompleteSpace (T ⊗[A] B)] [T2Space (T ⊗[A] B)] [IsModuleTopology T (T ⊗[A] B)]
    [UniformSpace (O ⊗[A] B)] [IsUniformAddGroup (O ⊗[A] B)] [IsTopologicalRing (O ⊗[A] B)] [IsTateRing (O ⊗[A] B)]
    [CompleteSpace (O ⊗[A] B)] [T2Space (O ⊗[A] B)] [IsModuleTopology O (O ⊗[A] B)]

/-- A uniform algebra on the prefix and complete Tate algebras on the
other three members suffice. The algebra over the global ring may be
nonflat, and need not have a topology. -/
theorem universal_tensor
    {l : D →+* S} {r : D →+* T} {s : S →+* O} {t : T →+* O}
    (al : ∀ a, l (algebraMap A D a) = algebraMap A S a)
    (ar : ∀ a, r (algebraMap A D a) = algebraMap A T a)
    (as' : ∀ a, s (algebraMap A S a) = algebraMap A O a)
    (at' : ∀ a, t (algebraMap A T a) = algebraMap A O a)
    (f : D) (hl : Inside f l) (hr : Exterior f r) (ho : Overlap f (s.comp l))
    (hs : Continuous s) (ht : Continuous t) (hc : ∀ x, s (l x) = t (r x)) :
    let L := change A B l al
    let R := change A B r ar
    let P := change A B s as'
    let Q := change A B t at'
    let g := algebraMap D (D ⊗[A] B) f
    StrictCut L R P Q ∧ IsPowerBounded (L g) ∧ Outside (R g) ∧ Overlap g (P.comp L) := by
  have hl' := hl.tensor B l al
  have hr' := hr.tensor B r ar
  have ho' : Overlap (algebraMap D (D ⊗[A] B) f) ((change A B s as').comp (change A B l al)) := by
    rw [change_comp]
    exact ho.tensor B (s.comp l) (fun a ↦ by rw [RingHom.comp_apply,al,as'])
  refine ⟨universal_cut _ hl' hr' ho' (push_change B s as' hs).cr
    (push_change B t at' ht).cr ?_,hl'.2.1,hr'.2.1,ho'⟩
  intro x
  induction x with
  | tmul d b => rw [change_tmul,change_tmul,change_tmul,change_tmul,hc]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end ScottishTwenty.Shell
end
