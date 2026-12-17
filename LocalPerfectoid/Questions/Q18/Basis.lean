module

public import LocalPerfectoid.Questions.Q18.InverseFrames

/-! # Compatible bases in a tower of finite free modules -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Frames

open Matrix Topology Filter

variable {p d n : ℕ}

abbrev Vectors (p d n : ℕ) := Fin d → ZMod (p ^ (n + 1))

def act (g : BasisSet p d n) : Vectors p d n ≃+ Vectors p d n :=
  (GeneralLinearGroup.toLin g).toLinearEquiv.toAddEquiv

theorem act_apply (g : BasisSet p d n) (v : Vectors p d n) :
    act g v = g.val *ᵥ v := rfl

theorem act_ext {g h : BasisSet p d n} (e : ∀ v, act g v = act h v) : g = h :=
  Units.ext (Matrix.ext_of_mulVec_single fun _ ↦ e _)

theorem act_mul (g h : BasisSet p d n) (v : Vectors p d n) :
    act (g * h) v = act g (act h v) :=
  (Matrix.mulVec_mulVec v g.val h.val).symm

theorem act_one (v : Vectors p d n) : act (1 : BasisSet p d n) v = v :=
  Matrix.one_mulVec _

theorem act_cast {i j : ℕ} (h : i ≤ j) (g : BasisSet p d j) (v : Vectors p d j) :
    (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) _) ∘ act g v =
      act (project p d i j h g) (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) _ ∘ v) :=
  funext (RingHom.map_mulVec _ g.val v)

variable [Fact p.Prime]

theorem matrix_of_surjection {m : ℕ} (r : ZMod (p ^ (m + 1)) →+* ZMod (p ^ (n + 1)))
    (f : Vectors p d m →+ Vectors p d n) (hf : Function.Surjective f) :
    ∃ g : BasisSet p d n, ∀ v, f v = act g (r ∘ v) := by
  let M := Matrix.of fun i j ↦ f (Pi.single j 1) i
  have e (v) : f v = M.mulVecLin (r ∘ v) := by
    have hv : v = ∑ j, (v j).val • (Pi.single j 1 : Vectors p d m) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp [Pi.single_apply, nsmul_eq_mul]
    conv_lhs => rw [hv, map_sum]
    funext i
    rw [Finset.sum_apply, mulVecLin_apply, mulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : r (v j) = ((v j).val : ZMod (p ^ (n + 1))) := by
      simpa using (map_natCast r (v j).val)
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Function.comp_apply, h, mul_comm]
    rfl
  have hs : Function.Surjective M.mulVecLin := by
    intro v
    obtain ⟨a, rfl⟩ := hf v
    exact ⟨_, (e a).symm⟩
  let u := LinearEquiv.ofBijective M.mulVecLin
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, rfl⟩)
  let y := LinearMap.GeneralLinearGroup.ofLinearEquiv u
  refine ⟨GeneralLinearGroup.toLin.symm y, fun v ↦ ?_⟩
  rw [e, act, GeneralLinearGroup.toLin.apply_symm_apply]
  rfl

theorem exists_act (u : Vectors p d n ≃+ Vectors p d n) :
    ∃ g : BasisSet p d n, ∀ v, u v = act g v :=
  matrix_of_surjection (RingHom.id _) u.toAddMonoidHom u.surjective

variable {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]

/-- Compatible bases exist for a tower of finite free modules of fixed rank
with surjective additive transition maps. -/
theorem compatible_bases (f : ∀ n, M (n + 1) →+ M n) (hf : ∀ n, Function.Surjective (f n))
    (hM : ∀ n, Nonempty (Vectors p d n ≃+ M n)) :
    ∃ e : ∀ n, Vectors p d n ≃+ M n,
      ∀ n v, f n (e (n + 1) v) = e n (modMap p n ∘ v) := by
  have h (n : ℕ) (x : Vectors p d n ≃+ M n) :
      ∃ y : Vectors p d (n + 1) ≃+ M (n + 1), ∀ v, f n (y v) = x (modMap p n ∘ v) := by
    obtain ⟨y⟩ := hM (n + 1)
    let l := x.symm.toAddMonoidHom.comp ((f n).comp y.toAddMonoidHom)
    obtain ⟨g, hg⟩ := matrix_of_surjection (modMap p n) l
      (x.symm.surjective.comp ((hf n).comp y.surjective))
    obtain ⟨a, ha⟩ := project_surjective d (Nat.le_succ _) g⁻¹
    refine ⟨(act a).trans y, fun v ↦ x.symm.injective ?_⟩
    change l (act a v) = x.symm (x _)
    rw [hg, x.symm_apply_apply]
    have k : modMap p n ∘ act a v = act (project p d n (n + 1) (Nat.le_succ _) a)
        (modMap p n ∘ v) := act_cast _ _ _
    rw [k, ha, ← act_mul, mul_inv_cancel, act_one]
  choose nextB hn using h
  let e := Nat.rec (motive := fun n ↦ Vectors p d n ≃+ M n)
    (Classical.choice (hM 0)) nextB
  exact ⟨e, fun n ↦ hn n (e n)⟩

end ScottishEighteen.Frames
end
