module
public import LocalPerfectoid.Questions.Q32.NilTensorBasic
public import LocalPerfectoid.Questions.Q32.NilLocalizationBasic

/-!
# Split nilpotent extensions under completed tensor product

The finite family of continuous coefficient maps passes to the completed
tensor product. Its expansion formula reduces nilpotence in the completed
ring to nilpotence of the finitely many differences of generators.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.SplitNil

open TauCeti.Huber TauCeti.Huber.CompletedTensor

private theorem nil_of_expand {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (I : R →+* S) (P : S →+* R) (v : ι → S) (L : ι → S →+ R)
    (left : ∀ x, P (I x) = x)
    (expand : ∀ y, ∑ i, I (L i y) * v i = y)
    (hn : ∀ i, IsNilpotent (v i - I (P (v i)))) (y : S) : IsNilpotent (y - I (P y)) := by
  rw [← expand y, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply isNilpotent_sum
  intro i _
  rw [map_mul, left, map_mul, ← mul_sub]
  obtain ⟨n,hn⟩ := hn i
  exact ⟨n, by rw [mul_pow, hn, mul_zero]⟩

variable (K A : Type*) {C B ι : Type*} [CommRing K] [CommRing A] [CommRing C] [CommRing B]
    [Algebra K A] [Algebra K C] [Algebra K B]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace B]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing C] [IsTopologicalRing B]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K C)] [IsAdicHom (algebraMap K B)]
    [IsTateRing A] [IsTateRing B] [Fintype ι]
    (d : SplitNil C B ι) (h : ∀ x, d.inc (algebraMap K C x) = algebraMap K B x)

include h in
theorem exists_tensor :
    ∃ D : SplitNil (CompletedTensor K A C) (CompletedTensor K A B) ι,
      (∀ a, D.inc (inl K A C a) = inl K A B a) ∧
      (∀ c, D.inc (inr K A C c) = inr K A B (d.inc c)) ∧
      (∀ a, D.proj (inl K A B a) = inl K A C a) ∧
      (∀ b, D.proj (inr K A B b) = inr K A C (d.proj b)) ∧
      (∀ i, D.v i = inr K A B (d.v i)) ∧
      (∀ i a b, D.l i (inl K A B a * inr K A B b) = inl K A C a * inr K A C (d.l i b)) := by
  obtain ⟨I,cI,Il,Ir⟩ := NilTensor.exists_ringLift K A d.inc d.ci h
  obtain ⟨P,cP,Pl,Pr⟩ := NilTensor.exists_ringLift K A d.proj d.cp
    (fun x => by rw [← h, d.left])
  let l (i : ι) : B →ₗ[K] C := {
    __ := d.l i
    map_smul' := fun x y => by
      change d.l i (x • y) = x • d.l i y
      rw [Algebra.smul_def, Algebra.smul_def, ← h, d.lin] }
  choose L cL Le using fun i => NilTensor.exists_addLift K A (l i) (d.cl i)
  have Lpure (i : ι) (a : A) (b : B) :
      L i (inl K A B a * inr K A B b) = inl K A C a * inr K A C (d.l i b) := Le i a b
  let v (i : ι) := inr K A B (d.v i)
  have left : ∀ x, P (I x) = x := by
    refine NilTensor.induction K A (P := fun x => P (I x) = x) ?_ ?_ ?_
    · exact isClosed_eq (cP.comp cI) continuous_id
    · intro a c
      rw [map_mul, Il, Ir, map_mul, Pl, Pr, d.left]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  have lin : ∀ i x y, L i (I x * y) = x * L i y := by
    intro i x y
    refine NilTensor.induction K A (P := fun z => L i (I z * y) = z * L i y)
      (isClosed_eq ((cL i).comp (cI.mul continuous_const)) (continuous_id.mul continuous_const))
      ?_ ?_ x
    · intro a c
      let z := inl K A C a * inr K A C c
      refine NilTensor.induction K A (P := fun t => L i (I z * t) = z * L i t)
        (isClosed_eq ((cL i).comp (continuous_const.mul continuous_id))
          (continuous_const.mul (cL i))) ?_ ?_ y
      · intro a' b
        unfold z
        rw [map_mul I, Il, Ir, mul_mul_mul_comm, ← map_mul (inl K A B),
          ← map_mul (inr K A B), Lpure, d.lin,
          map_mul (inl K A C), map_mul (inr K A C), Lpure, mul_mul_mul_comm]
      · intro s t hs ht
        rw [mul_add, map_add, map_add, hs, ht, mul_add]
    · intro s t hs ht
      rw [map_add, add_mul, map_add, hs, ht, add_mul]
  have expand : ∀ y, ∑ i, I (L i y) * v i = y := by
    refine NilTensor.induction K A (P := fun y => ∑ i, I (L i y) * v i = y) ?_ ?_ ?_
    · apply isClosed_eq _ continuous_id
      exact continuous_finsetSum _ fun i _ => (cI.comp (cL i)).mul continuous_const
    · intro a b
      simp only [Lpure, map_mul I, Il, Ir, v, mul_assoc, ← map_mul (inr K A B),
        ← Finset.mul_sum, ← map_sum, d.expand]
    · intro s t hs ht
      simp only [map_add, add_mul, Finset.sum_add_distrib, hs, ht]
  have hn (i : ι) : IsNilpotent (v i - I (P (v i))) := by
    unfold v
    rw [Pr, Ir, ← map_sub]
    exact (d.nil _).map _
  exact ⟨⟨I,P,cI,cP,left,nil_of_expand I P v L left expand hn,v,L,cL,lin,expand⟩,
    Il,Ir,Pl,Pr,fun _ => rfl,Lpure⟩

/-- Extension of a split nilpotent finite projective algebra by completed base change. -/
def tensor (h : ∀ x, d.inc (algebraMap K C x) = algebraMap K B x) :
    SplitNil (CompletedTensor K A C) (CompletedTensor K A B) ι :=
  (d.exists_tensor K A h).choose

end LocalPerfectoid.ScottishBook.SplitNil
