module
public import LocalPerfectoid.Questions.Q20.PrefixIntegral

/-! # Integral splitting on a finite prefix after tensoring the base cut -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct OpenTensor

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 280000

variable {A : Type} (B : Type) [CommRing A] [TopologicalSpace A] [CommRing B] [Algebra A B]
    {D S : Type} [CommRing D] [CommRing S] [Algebra A D] [Algebra A S]
    [TopologicalSpace D] [TopologicalSpace S] [IsTopologicalRing S] [IsTateRing S]
    {E F : ℕ → Type} [∀ i, CommRing (E i)] [∀ i, CommRing (F i)]
    [∀ i, Algebra A (E i)] [∀ i, Algebra A (F i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, IsTopologicalRing (E i)] [∀ i, IsTopologicalRing (F i)]
    [∀ i, IsTateRing (E i)] [∀ i, IsTateRing (F i)]
    {p : ℕ} [hp₀ : Fact p.Prime]

variable [UniformSpace (D ⊗[A] B)] [IsUniformAddGroup (D ⊗[A] B)]
    [IsTopologicalRing (D ⊗[A] B)] [IsTateRing (D ⊗[A] B)]
    [CompleteSpace (D ⊗[A] B)] [T2Space (D ⊗[A] B)]
    [IsModuleTopology D (D ⊗[A] B)]
    [UniformSpace (S ⊗[A] B)] [IsUniformAddGroup (S ⊗[A] B)]
    [IsTopologicalRing (S ⊗[A] B)] [IsTateRing (S ⊗[A] B)]
    [CompleteSpace (S ⊗[A] B)] [T2Space (S ⊗[A] B)]
    [IsModuleTopology S (S ⊗[A] B)]
    [∀ i, UniformSpace (E i ⊗[A] B)] [∀ i, IsUniformAddGroup (E i ⊗[A] B)]
    [∀ i, IsTopologicalRing (E i ⊗[A] B)] [∀ i, IsTateRing (E i ⊗[A] B)]
    [∀ i, CompleteSpace (E i ⊗[A] B)] [∀ i, T2Space (E i ⊗[A] B)]
    [∀ i, IsModuleTopology (E i) (E i ⊗[A] B)]
    [∀ i, UniformSpace (F i ⊗[A] B)] [∀ i, IsUniformAddGroup (F i ⊗[A] B)]
    [∀ i, IsTopologicalRing (F i ⊗[A] B)] [∀ i, IsTateRing (F i ⊗[A] B)]
    [∀ i, CompleteSpace (F i ⊗[A] B)] [∀ i, T2Space (F i ⊗[A] B)]
    [∀ i, IsModuleTopology (F i) (F i ⊗[A] B)]
    [IsPerfectoidTateRing p (D ⊗[A] B)]

include hp₀ in
/-- Use the integral cut in the opposite order. The inside is the last
shell, the outside restricts to all preceding shells. -/
theorem prefix_tensor
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i+1) →+* F i)
    (hL : ∀ i a, L i (algebraMap A (E i) a) = algebraMap A (F i) a)
    (hR : ∀ i a, R i (algebraMap A (E (i+1)) a) = algebraMap A (F i) a)
    {i : ℕ} (part : ∀ j, j ≤ i → S →+* E j)
    (hp : ∀ j h a, part j h (algebraMap A S a) = algebraMap A (E j) a)
    (hc : ∀ j h, Continuous (part j h))
    (hm : ∀ j (h : j < i) x, L j (part j h.le x) = R j (part (j+1) h x))
    {l : D →+* E (i+1)} {r : D →+* S}
    (al : ∀ a, l (algebraMap A D a) = algebraMap A (E (i+1)) a)
    (ar : ∀ a, r (algebraMap A D a) = algebraMap A S a)
    (f : D) (hl : Inside f l) (hr : Exterior f r) (ho : Overlap f ((R i).comp l))
    (cL : Continuous (L i)) (cR : Continuous (R i))
    (comm : ∀ x, R i (l x) = L i (part i le_rfl (r x)))
    (cD : Continuous (algebraMap A D)) (π : A) (hπ : IsTopologicallyNilpotent π)
    (z : F i ⊗[A] B) (hz : IsPowerBounded z) :
    let l' := fun j ↦ change A B (L j) (hL j)
    let r' := fun j ↦ change A B (R j) (hR j)
    ∃ x : ∀ j, E j ⊗[A] B, (∀ j, IsPowerBounded (x j)) ∧
      (∀ j, i+1 < j → x j = 0) ∧
      (∀ j, j < i → l' j (x j) - r' j (x (j+1)) = 0) ∧
      l' i (x i) - r' i (x (i+1)) = algebraMap (F i) (F i ⊗[A] B) (algebraMap A (F i) π) * z := by
  let P := fun j h ↦ change A B (part j h) (hp j h)
  have cP (j) (h : j ≤ i) : Continuous (P j h) :=
    (push_change B (part j h) (hp j h) (hc j h)).cr
  have mP (j) (h : j < i) (x : S ⊗[A] B) :
      change A B (L j) (hL j) (P j h.le x) =
        change A B (R j) (hR j) (P (j+1) h x) := by
    unfold P
    induction x with
    | tmul s b => rw [change_tmul,change_tmul,change_tmul,change_tmul,hm j h]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  have at' (a : A) : ((L i).comp (part i le_rfl)) (algebraMap A S a) = algebraMap A (F i) a := by
    rw [RingHom.comp_apply,hp,hL]
  have : IsUniform (D ⊗[A] B) := IsPerfectoidTateRing.isUniform p
  obtain ⟨H,hl',hr',ho'⟩ := universal_tensor B al ar (hR i) at' f hl hr ho cR
    (cL.comp (hc i le_rfl)) comm
  have hπ' : IsTopologicallyNilpotent
      (algebraMap D (D ⊗[A] B) (algebraMap A D π)) :=
    (hπ.map cD).map (continuous_algebraMap D (D ⊗[A] B))
  obtain ⟨y,x,hy,hx,he⟩ := (Laurent.image_mem _ _).mp
    (integral_cut (p := p) H _ hl' hr' ho' _ hπ' (-z) hz.neg)
  refine extend_prefix_integral (fun j ↦ change A B (L j) (hL j))
    (fun j ↦ change A B (R j) (hR j)) P cP mP hx hy ?_
  have ht : change A B ((L i).comp (part i le_rfl)) at' x =
      change A B (L i) (hL i) (P i le_rfl x) :=
    (DFunLike.congr_fun (change_comp B (hp i le_rfl) (hL i)) x).symm
  rw [ht,change_scalar,al,change_scalar,hR,mul_neg] at he
  exact neg_injective (by rw [neg_sub,he])

end ScottishTwenty.Shell
end
