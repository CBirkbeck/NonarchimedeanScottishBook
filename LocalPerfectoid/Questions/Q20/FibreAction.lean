module
public import LocalPerfectoid.Questions.Q20.UniversalSwan
public import LocalPerfectoid.Questions.Q20.EnvelopeCyclic

/-! # Equivariant seminormalization of a cyclic algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanMap
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A C B : Type} [CommRing A] [CommRing C] [CommRing B] [Algebra A C] [Algebra A B]
    {j : C →ₐ[A] B} (h : SwanMap j.toRingHom) (hs : SwanSeminormal B)

include h in
theorem injective [IsReduced B] {R : Type} [CommRing R] (f : B →+* R)
    (hk : ∀ c, f (j c) = 0 → IsNilpotent c) : Injective f := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply SwanAscent.faithful
  rw [map_zero]
  funext Q
  have : Q.val.IsPrime := Q.property
  let L := AlgebraicClosure Q.val.ResidueField
  let k := algebraMap Q.val.ResidueField L
  let ψ := k.comp (algebraMap B Q.val.ResidueField)
  let φ := f.rangeRestrict
  have hi : (φ.comp j.toRingHom).IsIntegral := by
    intro z
    obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective z
    exact (h.integral y).map φ
  obtain ⟨χ, hχ⟩ := (φ.comp j.toRingHom).exists_ringHom_comp_eq_of_isIntegral
    (ψ.comp j.toRingHom) hi (fun c hc ↦ RingHom.mem_ker.mpr
      (IsReduced.eq_zero _ ((hk c (congrArg Subtype.val (RingHom.mem_ker.mp hc))).map _)))
  have ht := h.unique (χ.comp φ) ψ (fun c ↦ DFunLike.congr_fun hχ c)
  have hx' : φ x = 0 := Subtype.ext hx
  have hu : ψ x = 0 := by rw [← ht, RingHom.comp_apply, hx', map_zero]
  exact k.injective (hu.trans (map_zero k).symm)

include h hs in
theorem periodic {n : ℕ} (g : C →ₐ[A] C) (hg : ∀ c, g^[n] c = c) :
    ∃ v : B →ₐ[A] B, (∀ x, v^[n] x = x) ∧ ∀ c, v (j c) = j (g c) := by
  obtain ⟨v, hv⟩ := h.algebra_lift hs (j.comp g)
  have he (m : ℕ) (c : C) : v^[m] (j c) = j (g^[m] c) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, hv, iterate_succ_apply']; rfl
  have := reduced_of_swan hs
  have hv' : (v ^ n).toRingHom = RingHom.id _ := h.unique _ _ fun c ↦ by
    change (v ^ n) (j c) = j c
    rw [AlgHom.coe_pow, he, hg]
  refine ⟨v, fun x ↦ ?_, hv⟩
  rw [← AlgHom.coe_pow]
  exact DFunLike.congr_fun hv' x

variable [Algebra.IsIntegral A C] {n : ℕ} [NeZero n]

include h hs in
/-- Extending the cyclic action to any seminormalization preserves its fixed ring. -/
theorem cyclic (hsA : SwanSeminormal A) (hu : IsUnit (n : A))
    (hi : Injective (algebraMap A C)) (g : C →ₐ[A] C) (hg : ∀ z, g^[n] z = z)
    (hf : ∀ z, g z = z → ∃ a, z = algebraMap A C a) :
    Injective (algebraMap A B) ∧ ∃ v : B →ₐ[A] B, (∀ z, v^[n] z = z) ∧
      (∀ z, v z = z → ∃ a, z = algebraMap A B a) ∧ ∀ c, v (j c) = j (g c) := by
  have := reduced_of_swan hs
  obtain ⟨R, _, _, _, i, u, hR, hsR, _, hu', he, hk⟩ := Envelope.cyclic hu hi g hg hf hsA
  obtain ⟨v, hv, hv'⟩ := h.periodic hs g hg
  obtain ⟨k, hk'⟩ := h.algebra_lift hsR i
  have hi' : Injective k := h.injective k.toRingHom
    (fun c hz ↦ hk c ((hk' c).symm.trans hz))
  have := reduced_of_swan hsR
  have ht := h.unique (k.comp v).toRingHom (u.comp k).toRingHom (fun c ↦ by
    change k (v (j c)) = u (k (j c))
    rw [hv', hk', hk', he])
  refine ⟨fun a b h ↦ hR <| by simpa only [k.commutes] using congrArg k h,
    v, hv, ?_, hv'⟩
  intro z hz
  have e : u (k z) = k (v z) := DFunLike.congr_fun ht.symm z
  obtain ⟨a, ha⟩ := hu' _ (e.trans (congrArg k hz))
  exact ⟨a, hi' (ha.trans (k.commutes a).symm)⟩

end ScottishTwenty.SwanMap
end
