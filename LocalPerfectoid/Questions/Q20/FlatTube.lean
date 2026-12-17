module
public import LocalPerfectoid.Questions.Q20.FlatRegular
public import LocalPerfectoid.Questions.Q20.FlatCut

/-! # Faithful flatness of linear equations with nilpotent leading coefficient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open Function TensorProduct Polynomial

variable {R M : Type} [CommRing R] [CommRing M] [Algebra R M] {π : R}

private theorem neg_regular (x : M) (hx : IsRegular x) : IsRegular (-x) := by
  apply (Commute.isRegular_iff (fun b ↦ Commute.all _ b)).mpr
  intro a b hab
  apply hx.left
  dsimp only at hab ⊢
  rwa [neg_mul, neg_mul, neg_inj] at hab

private theorem tube_aux (t q r : M) (ht : ∃ n : ℕ, 0 < n ∧ algebraMap R M π ∣ t ^ n)
    (hq : ∃ m : ℕ, 0 < m ∧ algebraMap R M π ∣ q ^ m - r)
    (E : Type) [CommRing E] [Algebra R E] (hE : IsNilpotent (algebraMap R E π))
    (P : (E ⊗[R] M[X]) → Prop)
    (hpow : ∀ x (m : ℕ), 0 < m → P (x ^ m) → P x)
    (hneg : ∀ x, P x → P (-x))
    (hsub : ∀ x z, P x → IsNilpotent z → P (x - z))
    (hr : P ((1 : E) ⊗ₜ[R] C r)) : P ((1 : E) ⊗ₜ[R] (C t * X - C q)) := by
  let u : M[X] →ₐ[R] E ⊗[R] M[X] := Algebra.TensorProduct.includeRight
  let g := u.toRingHom.comp C
  have hn : IsNilpotent (g (algebraMap R M π)) := by
    change IsNilpotent (u (algebraMap R M[X] π))
    rw [u.commutes, IsScalarTower.algebraMap_apply R E (E ⊗[R] M[X]) π]
    exact hE.map _
  have hd (x : M) (hx : algebraMap R M π ∣ x) : IsNilpotent (g x) := by
    obtain ⟨a, rfl⟩ := hx
    rw [map_mul]
    exact (Commute.all _ _).isNilpotent_mul_right hn
  obtain ⟨n, _, hnt⟩ := ht
  obtain ⟨m, hm, hmq⟩ := hq
  have htn : IsNilpotent (g t * u X) := by
    apply (Commute.all _ _).isNilpotent_mul_right
    apply IsNilpotent.of_pow (m := n)
    rw [← map_pow]
    exact hd _ hnt
  have hqn : IsNilpotent (g r - (g q) ^ m) := by
    have he := hd _ hmq
    rw [map_sub, map_pow] at he
    simpa only [neg_sub] using he.neg
  change P (g r) at hr
  have hQ : P (g q) := hpow _ m hm (by
    simpa only [sub_sub_cancel] using hsub _ _ hr hqn)
  change P (u _)
  rw [map_sub, map_mul]
  change P (g t * u X - g q)
  simpa only [neg_sub] using hneg _ (hsub _ _ hQ htn)

/-- A single linear equation gives a cover on every nilpotent thickening if its leading
coefficient is nilpotent there and a power of its constant term agrees up to a nilpotent
with a universally regular nonunit. -/
theorem tube (hf : FlatAt π M) (t q r : M)
    (ht : ∃ n : ℕ, 0 < n ∧ algebraMap R M π ∣ t ^ n)
    (hq : ∃ m : ℕ, 0 < m ∧ algebraMap R M π ∣ q ^ m - r)
    (hr : ∀ (E : Type) [CommRing E] [Algebra R E], IsNilpotent (algebraMap R E π) →
      IsRegular ((1 : E) ⊗ₜ[R] r))
    (hu : ∀ (E : Type) [CommRing E] [Algebra R E] [Nontrivial E],
      IsNilpotent (algebraMap R E π) → ¬IsUnit ((1 : E) ⊗ₜ[R] r))
    {T : Type} [CommRing T] [Algebra M T] [Algebra R T] [IsScalarTower R M T]
    (f : M[X] →ₐ[M] T) (hs : Surjective f)
    (hk : RingHom.ker f.toRingHom = Ideal.span {C t * X - C q}) : FlatAt π T := by
  apply hf.polynomial.quotient_regular (C t * X - C q) (f.restrictScalars R) hs hk
  · intro E _ _ hE
    refine tube_aux t q r ht hq E hE IsRegular ?_ ?_
      (fun _ _ h ↦ regular_sub_nil h) (regular_tensor_C (hr E hE))
    · intro x m hm hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [pow_succ, isRegular_mul_iff] at hx
      exact hx.2
    · exact neg_regular
  · intro E _ _ _ hE
    exact tube_aux t q r ht hq E hE (fun x ↦ ¬IsUnit x)
      (fun _ m _ h u ↦ h (u.pow m)) (fun _ h u ↦ h ((IsUnit.neg_iff _).mp u))
      (fun _ _ h ↦ nonunit_sub_nil h) (nonunit_tensor_C (hu E hE))

end ScottishTwenty.Purity.FlatAt
end
