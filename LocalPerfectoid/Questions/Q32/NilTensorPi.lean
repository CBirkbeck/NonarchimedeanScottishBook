module
public import LocalPerfectoid.Questions.Q32.NilTensorBasic
public import LocalPerfectoid.Shared.PerfectoidStable
public import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra

/-! # Completed base change of a finite split algebra -/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.NilTensor
open TauCeti.Huber TauCeti.Huber.CompletedTensor TauCeti.Perfectoid

section
variable (A ι : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Fintype ι]

theorem pi_perfectoid (p : ℕ) [IsPerfectoidTateRing p A] :
    letI : IsTateRing (ι → A) := IsTateRing.of_isModuleTopology (A := A)
    IsPerfectoidTateRing p (ι → A) := by
  refine Fintype.induction_empty_option (P := fun σ _ =>
    letI : IsTateRing (σ → A) := IsTateRing.of_isModuleTopology (A := A)
    IsPerfectoidTateRing p (σ → A)) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ := Fintype.ofEquiv β e.symm
    have : IsTateRing (α → A) := IsTateRing.of_isModuleTopology (A := A)
    have : IsTateRing (β → A) := IsTateRing.of_isModuleTopology (A := A)
    have : IsPerfectoidTateRing p (α → A) := ih
    exact IsPerfectoidTateRing.of_ringEquiv (RingEquiv.piCongrLeft' (fun _ => A) e)
      (continuous_pi fun i => continuous_apply (e.symm i))
      (by rw [RingEquiv.piCongrLeft'_symm]; exact continuous_pi fun i => continuous_apply (e i))
  · have : IsTateRing (PEmpty → A) := IsTateRing.of_isModuleTopology (A := A)
    exact isPerfectoidTateRing_of_subsingleton _ _
  · intro α _ ih
    have : IsTateRing (α → A) := IsTateRing.of_isModuleTopology (A := A)
    have : IsTateRing (Option α → A) := IsTateRing.of_isModuleTopology (A := A)
    have : IsPerfectoidTateRing p (α → A) := ih
    let e : (Option α → A) ≃+* A × (α → A) := {
      __ := Equiv.piOptionEquivProd (β := fun _ => A)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
    apply IsPerfectoidTateRing.of_ringEquiv e.symm
    · apply continuous_pi
      rintro (_ | i)
      · exact continuous_fst
      · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply none).prodMk (continuous_pi fun i => continuous_apply (some i))

end

variable (K A ι : Type) [CommRing K] [CommRing A] [TopologicalSpace K] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing K] [IsTopologicalRing A] [Algebra K A]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K (ι → K))]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Fintype ι]

theorem pi_equiv :
    ∃ e : CompletedTensor K A (ι → K) ≃+* (ι → A), Continuous e ∧ Continuous e.symm := by
  classical
  have : IsTateRing (ι → A) := IsTateRing.of_isModuleTopology (A := A)
  let φ : A →+* (ι → A) := RingHom.pi fun _ => RingHom.id _
  let ψ : (ι → K) →+* (ι → A) := RingHom.pi fun i =>
    (algebraMap K A).comp (Pi.evalRingHom _ i)
  have hφ : Continuous φ := continuous_pi fun _ => continuous_id
  have hψ : Continuous ψ := continuous_pi fun i =>
    (inferInstance : IsAdicHom (algebraMap K A)).continuous.comp (continuous_apply i)
  have he : φ.comp (algebraMap K A) = ψ.comp (algebraMap K (ι → K)) := rfl
  let F := CompletedTensor.lift _ _ he hφ hψ
  have hF : Continuous F := continuous_lift _ _ _ _ _
  have Fl (a : A) : F (inl K A (ι → K) a) = φ a := lift_inl _ _ _ _ _ _
  have Fr (b : ι → K) : F (inr K A (ι → K) b) = ψ b := lift_inr _ _ _ _ _ _
  let E (i : ι) : ι → K := Pi.single i 1
  let S (x : ι → A) := ∑ i, inl K A (ι → K) (x i) * inr K A (ι → K) (E i)
  have hS : Continuous S := continuous_finsetSum _ fun i _ =>
    ((continuous_inl K A (ι → K)).comp (continuous_apply i)).mul continuous_const
  have hSF : Function.LeftInverse S F := by
    refine NilTensor.induction K A (P := fun z => S (F z) = z)
      (isClosed_eq (hS.comp hF) continuous_id) ?_ ?_
    · intro a b
      rw [map_mul,Fl,Fr]
      change ∑ i, inl K A (ι → K) (a * algebraMap K A (b i)) * inr K A (ι → K) (E i) = _
      have hb : ∑ i, algebraMap K (ι → K) (b i) * E i = b := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · change b j * (Pi.single j (1:K) : ι → K) j = b j
          simp
        · intro i _ hi
          change b i * (Pi.single i (1:K) : ι → K) j = 0
          simp [Ne.symm hi]
        · simp
      simp only [map_mul (inl K A (ι → K)), inl_algebraMap, mul_assoc]
      have h (a : K) : algebraMap K (CompletedTensor K A (ι → K)) a =
          inr K A (ι → K) (algebraMap K (ι → K) a) := (inr_algebraMap _ _ _ _).symm
      simp only [h, ← map_mul (inr K A (ι → K)), ← Finset.mul_sum, ← map_sum, hb]
    · intro x y hx hy
      rw [map_add]
      simp only [S,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  have hFS : Function.RightInverse S F := by
    intro x
    ext j
    simp only [S,map_sum,map_mul,Fl,Fr,Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · change x j * algebraMap K A ((Pi.single j (1:K) : ι → K) j) = x j
      simp
    · intro i _ hi
      change x i * algebraMap K A ((Pi.single i (1:K) : ι → K) j) = 0
      simp [Ne.symm hi]
    · simp
  exact ⟨{F with invFun := S, left_inv := hSF, right_inv := hFS},hF,hS⟩

theorem pi_stable (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A] :
    IsStablyUniform (CompletedTensor K A (ι → K)) := by
  have : IsTateRing (ι → A) := IsTateRing.of_isModuleTopology (A := A)
  have : IsPerfectoidTateRing p (ι → A) := pi_perfectoid A ι p
  obtain ⟨e,h,h'⟩ := pi_equiv K A ι
  have : IsPerfectoidTateRing p (CompletedTensor K A (ι → K)) :=
    IsPerfectoidTateRing.of_ringEquiv e.symm h' h
  exact Step.stable p _

end LocalPerfectoid.ScottishBook.NilTensor
