module
public import LocalPerfectoid.Questions.Q20.EnvelopeAction
public import LocalPerfectoid.Questions.Q20.Ambient
public import LocalPerfectoid.Questions.Q20.SwanLimit
public import LocalPerfectoid.Questions.Q20.PrimeAction

/-! # A cyclic integral algebra admits an equivariant Swan enlargement -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function Finset TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {n : ℕ} [NeZero n] (hu : IsUnit (n : A)) (hi : Injective (algebraMap A B))
    (g : B →ₐ[A] B) (hg : ∀ z, g^[n] z = z)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)

include hu hi hg hf in
theorem cyclic (hs : SwanSeminormal A) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra.IsIntegral A C)
      (j : B →ₐ[A] C) (v : C →ₐ[A] C),
      Injective (algebraMap A C) ∧ SwanSeminormal C ∧ (∀ z, v^[n] z = z) ∧
      (∀ z, v z = z → ∃ a, z = algebraMap A C a) ∧
      (∀ x, v (j x) = j (g x)) ∧ ∀ x, j x = 0 → IsNilpotent x := by
  have := reduced_of_swan hs
  obtain ⟨R, _, _, _, _, i, u, hA, hR, hu', he, hk⟩ := ambient hi g hg
  let T := i.range
  let C := ring T
  have hT (x : R) (hx : x ∈ T) : u x ∈ T := by
    obtain ⟨b, rfl⟩ := hx
    exact ⟨g b, (he b).symm⟩
  have hfix (x : R) (hx : x ∈ T) (hx' : u x = x) : ∃ a : A, x = algebraMap A R a := by
    obtain ⟨b, rfl⟩ := hx
    change u (i b) = i b at hx'
    change ∃ a, i b = algebraMap A R a
    obtain ⟨a, ha⟩ := hf _ (cyclic_sum g hg b)
    obtain ⟨d, hd⟩ := hu.dvd (a := a)
    have hpow (k : ℕ) : i (g^[k] b) = i b := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', ← he, ih, hx']
    have huR : IsUnit (n : R) := by rw [← map_natCast (algebraMap A R)]; exact hu.map _
    refine ⟨d, huR.mul_left_cancel ?_⟩
    have e := congrArg i ha
    rw [map_sum, i.commutes, hd, map_mul, map_natCast] at e
    simpa only [hpow, sum_const, card_range, nsmul_eq_mul] using e
  let j := i.codRestrict C fun x ↦ le T (show i x ∈ T from ⟨x, rfl⟩)
  let v := (u.comp C.val).codRestrict C fun x ↦ stable u hT x.property
  have hval (m : ℕ) (z : C) : (v^[m] z).val = u^[m] z.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply', iterate_succ_apply' u]
      exact congrArg u ih
  refine ⟨C, inferInstance, inferInstance, inferInstance, j, v,
    fun _ _ h ↦ hA (congrArg Subtype.val h), swan T hR,
    fun z ↦ Subtype.ext ((hval n z).trans (hu' _)), ?_,
    fun x ↦ Subtype.ext (he x), fun x h ↦ hk x (congrArg Subtype.val h)⟩
  intro z hz
  obtain ⟨a, ha⟩ := fixed u hT hu' hA hs hu hfix z.property (congrArg Subtype.val hz)
  exact ⟨a, Subtype.ext ha⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [hp : Fact n.Prime] [IsPerfectoidTateRing n A]

include hu hi hg hf hp in
/-- The input algebra can be nonreduced. The output algebra has perfectoid
uniform completion and the equivariant map kills exactly the nilradical. -/
theorem prime :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra.IsIntegral A C)
      (j : B →ₐ[A] C) (v : C →ₐ[A] C),
      Injective (algebraMap A C) ∧ SwanSeminormal C ∧ (∀ z, v^[n] z = z) ∧
      (∀ z, v z = z → ∃ a, z = algebraMap A C a) ∧
      (∀ x, v (j x) = j (g x)) ∧ (∀ x, j x = 0 ↔ IsNilpotent x) ∧
      ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
        PerfectoidCompletion C w n hw := by
  obtain ⟨C, _, _, _, j, v, hC, hs, hv, hf', he, hk⟩ :=
    cyclic hu hi g hg hf (Laurent.perfectoid_swan (p := n))
  have := reduced_of_swan hs
  exact ⟨C, _, _, _, j, v, hC, hs, hv, hf', he,
    fun x ↦ ⟨hk x, fun h ↦ IsReduced.eq_zero _ (h.map j)⟩,
    Cyclo.perfectoid hu hs hC v hv hf'⟩

end ScottishTwenty.Envelope
end
