module
public import LocalPerfectoid.Questions.Q25.JointGraph

/-! # Comparing dense uniform realizations of a varying tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

set_option maxHeartbeats 1800000

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C)
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B)


variable [IsUniform C] [IsUniform B]
    {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    (u : ∀ i, A i →+* C) (v : ∀ i, A i →+* B)
    (hu : ∀ i j h, (u j).comp (σ i j h) = u i)
    (hv : ∀ i j h, (v j).comp (σ i j h) = v i)
    (uc : Continuous (u 0)) (vc : Continuous (v 0))
    (du : Dense (⋃ i, Set.range (u i))) (dv : Dense (⋃ i, Set.range (v i)))

include hu hv uc vc du in
theorem varying_map (hp : ∀ i a, u i a ∈ R.plus → v i a ∈ S.plus) :
    ∃ f : C →+* B, Continuous f ∧ ∀ i a, f (u i a) = v i a := by
  let J : Subring (C × B) := ⨆ i, ((u i).prod (v i)).range
  have hm : Monotone (fun i ↦ ((u i).prod (v i)).range) := by
    rintro i j h _ ⟨a,rfl⟩
    exact ⟨σ i j h a,Prod.ext (RingHom.congr_fun (hu i j h) a)
      (RingHom.congr_fun (hv i j h) a)⟩
  let w (i : ℕ) := ((u i).prod (v i)).codRestrict J
    (fun a ↦ le_iSup (fun n ↦ ((u n).prod (v n)).range) i ⟨a,rfl⟩)
  have hd : DenseRange (fun x : J ↦ x.val.1) := by
    apply du.mono
    intro c hc
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hc
    exact ⟨w i a,rfl⟩
  have hi (x : J) : x.val.1 ∈ R.plus → x.val.2 ∈ S.plus := by
    obtain ⟨i,a,ha⟩ := (Subring.mem_iSup_of_directed hm.directed_le).mp x.property
    rw [←ha]
    exact hp i a
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A 0)
  have ht := hπ.map (show Continuous ((u 0).prod (v 0)) from uc.prodMk vc)
  obtain ⟨f,hf,_,he⟩ := extend_joint R S J hi hd (w 0 π) (hπ.isUnit.map _) ht.isTopologicallyNilpotent
  exact ⟨f,hf,fun i a ↦ he (w i a)⟩

include hu hv uc vc du dv in
theorem varying_equiv (hp : ∀ i a, u i a ∈ R.plus ↔ v i a ∈ S.plus) :
    ∃ e : C ≃+* B, Continuous e ∧ Continuous e.symm ∧ ∀ i a, e (u i a) = v i a := by
  obtain ⟨f,hf,hfu⟩ := varying_map R S σ u v hu hv uc vc du (fun i a ↦ (hp i a).mp)
  obtain ⟨g,hg,hgv⟩ := varying_map S R σ v u hv hu vc uc dv (fun i a ↦ (hp i a).mpr)
  have hl : LeftInverse g f := by
    intro c
    refine closure_minimal ?_ (isClosed_eq (hg.comp hf) continuous_id) (du c)
    intro x hx
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hx
    exact (congrArg g (hfu i a)).trans (hgv i a)
  have hr : RightInverse g f := by
    intro b
    refine closure_minimal ?_ (isClosed_eq (hf.comp hg) continuous_id) (dv b)
    intro x hx
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hx
    exact (congrArg f (hgv i a)).trans (hfu i a)
  exact ⟨{ f with invFun := g, left_inv := hl, right_inv := hr },hf,hg,hfu⟩

end ScottishTwentyFive.Eventual.Rigid
end
