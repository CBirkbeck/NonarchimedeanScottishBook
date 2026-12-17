module
public import LocalPerfectoid.Questions.Q20.LaurentUniversal
public import LocalPerfectoid.Questions.Q20.OpenChange
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Base change of the Laurent universal properties along a topological pushout -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TensorProduct OpenTensor

section
variable {A B S T : Type} [CommRing A] [TopologicalSpace A]
  [CommRing B] [TopologicalSpace B] [CommRing S] [TopologicalSpace S]
  [CommRing T] [TopologicalSpace T]

/-- A pushout square of topological commutative rings. -/
structure Push (a : A →+* B) (b : S →+* T) (l : A →+* S) (r : B →+* T) : Prop where
  ca : Continuous a
  cb : Continuous b
  cr : Continuous r
  comm : r.comp a = b.comp l
  lift : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (ρ : B →+* R) (σ : S →+* R), Continuous ρ → Continuous σ → ρ.comp a = σ.comp l →
      ∃! k : T →+* R, Continuous k ∧ k.comp r = ρ ∧ k.comp b = σ

variable {a : A →+* B} {b : S →+* T} {l : A →+* S} {r : B →+* T}
  {f : A}

theorem Push.extend (h : Push a b l r)
    {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (ρ : B →+* R) (hρ : Continuous ρ)
    (he : ∃! σ : S →+* R, Continuous σ ∧ σ.comp l = ρ.comp a) :
    ∃! k : T →+* R, Continuous k ∧ k.comp r = ρ := by
  obtain ⟨σ, ⟨hσ, hs⟩, hu⟩ := he
  obtain ⟨k, ⟨hk, hr, hb⟩, hv⟩ := h.lift R ρ σ hρ hσ hs.symm
  refine ⟨k, ⟨hk, hr⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  apply hv j
  refine ⟨hj, hj', hu _ ⟨hj.comp h.cb, ?_⟩⟩
  rw [RingHom.comp_assoc, ← h.comm, ← RingHom.comp_assoc, hj']

variable [IsTopologicalRing S] [IsTopologicalRing T] [IsTateRing S]

theorem Outside.map {x : S} (hx : Outside x) (hb : Continuous b) : Outside (b x) := by
  obtain ⟨y, hy, hy'⟩ := hx
  exact ⟨b y, by rw [← map_mul, hy, map_one], hy'.map_of_isTateRing hb.continuousAt⟩

theorem Inside.push (h : Inside f l) (H : Push a b l r) : Inside (a f) r := by
  have he : r (a f) = b (l f) := DFunLike.congr_fun H.comm f
  refine ⟨H.cr, he.symm ▸ h.2.1.map_of_isTateRing H.cb.continuousAt, ?_⟩
  intro R _ _ _ _ _ _ _ ρ hρ h₁
  exact H.extend ρ hρ (h.2.2 R (ρ.comp a) (hρ.comp H.ca) h₁)

theorem Exterior.push (h : Exterior f l) (H : Push a b l r) : Exterior (a f) r := by
  have he : r (a f) = b (l f) := DFunLike.congr_fun H.comm f
  refine ⟨H.cr, he.symm ▸ h.2.1.map H.cb, ?_⟩
  intro R _ _ _ _ _ _ _ ρ hρ h₁
  exact H.extend ρ hρ (h.2.2 R (ρ.comp a) (hρ.comp H.ca) h₁)

theorem Overlap.push (h : Overlap f l) (H : Push a b l r) : Overlap (a f) r := by
  have he : r (a f) = b (l f) := DFunLike.congr_fun H.comm f
  refine ⟨H.cr, he.symm ▸ h.2.1.map_of_isTateRing H.cb.continuousAt,
    he.symm ▸ h.2.2.1.map H.cb, ?_⟩
  intro R _ _ _ _ _ _ _ ρ hρ h₁ h₂
  exact H.extend ρ hρ (h.2.2.2 R (ρ.comp a) (hρ.comp H.ca) h₁ h₂)
end

section
variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
  [Algebra A B] [Algebra A S] {R : Type} [CommRing R]

theorem tensor_eq {k j : S ⊗[A] B →+* R}
    (hi : k.comp (incl A B S) = j.comp (incl A B S))
    (hs : k.comp (algebraMap S (S ⊗[A] B)) = j.comp (algebraMap S (S ⊗[A] B))) :
    k = j := by
  ext x
  · exact DFunLike.congr_fun hs x
  · exact DFunLike.congr_fun hi x

variable [TopologicalSpace S] [TopologicalSpace (S ⊗[A] B)] [IsModuleTopology S (S ⊗[A] B)]
  [TopologicalSpace R] [IsTopologicalRing R]

theorem tensor_lift (ρ : B →+* R) (σ : S →+* R) (hσ : Continuous σ)
    (he : ρ.comp (algebraMap A B) = σ.comp (algebraMap A S)) :
    ∃! k : S ⊗[A] B →+* R, Continuous k ∧
      k.comp (incl A B S) = ρ ∧ k.comp (algebraMap S (S ⊗[A] B)) = σ := by
  let _ := (σ.comp (algebraMap A S)).toAlgebra
  let u : S →ₐ[A] R := { σ with commutes' := fun _ ↦ rfl }
  let v : B →ₐ[A] R := { ρ with commutes' := fun x ↦ DFunLike.congr_fun he x }
  let k := (Algebra.TensorProduct.lift u v (fun _ _ ↦ Commute.all _ _)).toRingHom
  have ht (s : S) (b : B) : k (s ⊗ₜ[A] b) = σ s * ρ b :=
    Algebra.TensorProduct.lift_tmul u v _ s b
  have hi : k.comp (incl A B S) = ρ := by
    ext b
    rw [RingHom.comp_apply, incl_apply, ht, map_one, one_mul]
  have hs : k.comp (algebraMap S (S ⊗[A] B)) = σ := by
    ext s
    change k (s ⊗ₜ[A] (1 : B)) = _
    rw [ht, map_one, mul_one]
  refine ⟨k, ⟨IsModuleTopology.continuous_of_ringHom (R := S) k (hs.symm ▸ hσ), hi, hs⟩, ?_⟩
  rintro j ⟨_, hi', hs'⟩
  exact tensor_eq (hi'.trans hi.symm) (hs'.trans hs.symm)

end
end ScottishTwenty.Shell
end
