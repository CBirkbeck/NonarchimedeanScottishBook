module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Splitting finite algebras over algebraically closed fields

The Chinese remainder theorem applied to high powers of maximal ideals gives
a product of local factors. On each factor include the ground field as constants
and take the residue morphism back. This also covers the zero algebra, whose
maximal spectrum is empty.
-/

public section
namespace LocalPerfectoid.ScottishBook

/-- A finite commutative algebra over an algebraically closed field is a
split nilpotent thickening of a finite product of copies of that field. -/
theorem artin_split (K B : Type) [Field K] [IsAlgClosed K] [CommRing B]
    [Algebra K B] [Module.Finite K B] :
    ∃ (ι : Type) (_ : Fintype ι) (i : (ι → K) →ₐ[K] B) (r : B →ₐ[K] (ι → K)),
      (∀ x, r (i x) = x) ∧ ∀ y, IsNilpotent (y - i (r y)) := by
  classical
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_nilradical B
  have hn' : (nilradical B)^(n+1) = ⊥ := by rw [pow_succ,hn,zero_mul]; rfl
  let J := fun m : MaximalSpectrum B ↦ m.asIdeal ^ (n+1)
  let E : B ≃ₐ[B] ∀ m, B ⧸ J m :=
    (AlgEquiv.quotientBot B B).symm.trans
      ((Ideal.quotientEquivAlgOfEq B hn'.symm).trans (IsArtinianRing.quotNilradicalPowEquivPi B _))
  let L : (MaximalSpectrum B → K) →ₐ[K] ∀ m, B ⧸ J m :=
    AlgHom.pi fun m ↦ (Algebra.ofId K (B ⧸ J m)).comp (Pi.evalAlgHom K (fun _ ↦ K) m)
  let i := (E.restrictScalars K).symm.toAlgHom.comp L
  let e (m : MaximalSpectrum B) : K ≃ₐ[K] B ⧸ m.asIdeal :=
    AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let r : B →ₐ[K] (MaximalSpectrum B → K) :=
    AlgHom.pi fun m ↦ (e m).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m.asIdeal)
  have hi (x : MaximalSpectrum B → K) (m : MaximalSpectrum B) :
      Ideal.Quotient.mk m.asIdeal (i x) = e m (x m) := by
    let q := Ideal.Quotient.factorₐ K
      (show J m ≤ m.asIdeal from Ideal.pow_le_self (Nat.succ_ne_zero _))
    have hE : E (i x) = L x := (E.restrictScalars K).apply_symm_apply _
    have he : Ideal.Quotient.mk (J m) (i x) = algebraMap K (B ⧸ J m) (x m) := by
      have hu := congrFun (E.commutes (i x)) m
      change E (i x) m = Ideal.Quotient.mk (J m) (i x) at hu
      rw [← hu,hE]
      rfl
    exact (congrArg q he).trans (q.commutes (x m))
  refine ⟨MaximalSpectrum B,Fintype.ofFinite _,i,r,?_,?_⟩
  · intro x
    funext m
    change (e m).symm (Ideal.Quotient.mk m.asIdeal (i x)) = x m
    rw [hi,AlgEquiv.symm_apply_apply]
  · intro y
    rw [← mem_nilradical, IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
    intro m
    rw [← Ideal.Quotient.eq,hi]
    exact ((e m).apply_symm_apply _).symm

end LocalPerfectoid.ScottishBook
