module
public import LocalPerfectoid.Questions.Q20.Evaluation
public import LocalPerfectoid.Questions.Q20.SwanAscent
public import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The universal mapping property of subintegral extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open Descent Function

variable {C B P : Type} [CommRing C] [CommRing B] [CommRing P]

/-- An integral map, surjective on spectra, with just one rational value
for each element on each reduced fibre. Nilpotents in the source are allowed. -/
structure Subintegral (j : C →+* B) : Prop where
  integral : j.IsIntegral
  support : ∀ c, j c = 0 → IsNilpotent c
  scalar : ∀ (q : Ideal C) [q.IsPrime] (x : B),
    ∃ s a : C, s ∉ q ∧ j s * x - j a ∈ (q.map j).radical

namespace Subintegral

variable {j : C →+* B} (h : Subintegral j)

include h in
/-- Agreement on the original algebra gives agreement into all reduced targets. -/
theorem unique [IsReduced P] (f g : B →+* P) (he : ∀ c, f (j c) = g (j c)) :
    f = g := by
  ext x
  apply SwanAscent.faithful
  funext Q
  have : Q.val.IsPrime := Q.property
  let k := algebraMap P Q.val.ResidueField
  let u := k.comp f
  let v := k.comp g
  let q := RingHom.ker (u.comp j)
  have : q.IsPrime := RingHom.ker_isPrime _
  have he' (c : C) : u (j c) = v (j c) := congrArg k (he c)
  obtain ⟨s, a, hs, ha⟩ := h.scalar q x
  have hr (w : B →+* Q.val.ResidueField) (hw : ∀ c, u (j c) = w (j c)) :
      u (j s) * w x = u (j a) := by
    have hl : q.map j ≤ RingHom.ker w := Ideal.map_le_iff_le_comap.mpr
      (fun c hc ↦ show w (j c) = 0 from (hw c).symm.trans hc)
    have hz : w (j s * x - j a) = 0 :=
      (Ideal.IsPrime.isRadical (RingHom.ker_isPrime w))
        (Ideal.radical_mono hl ha)
    rw [map_sub, map_mul, sub_eq_zero] at hz
    rwa [hw s, hw a]
  exact mul_left_cancel₀ (show u (j s) ≠ 0 from hs) ((hr u fun _ ↦ rfl).trans (hr v he').symm)

include h in
theorem scalar_map {D : Type} [CommRing D] [Algebra P D] (f : B →+* D) (e : C →+* P)
    (he : ∀ c, f (j c) = algebraMap P D (e c))
    (x : B) (Q : Ideal P) [Q.IsPrime] : ScalarFibre Q (f x) := by
  obtain ⟨s, a, hs, m, hm⟩ := h.scalar (Q.comap e) x
  refine ⟨e s, e a, hs, m, ?_⟩
  have hl : (Q.comap e).map j ≤ (Q.map (algebraMap P D)).comap f :=
    Ideal.map_le_iff_le_comap.mpr (fun c hc ↦ by
      rw [Ideal.mem_comap, Ideal.mem_comap, he]
      exact Ideal.mem_map_of_mem _ hc)
  have hz := hl hm
  rw [Ideal.mem_comap, map_pow, map_sub, map_mul, he, he] at hz
  exact hz

include h in
/-- Any map to a Swan-seminormal ring extends uniquely. We first extend to
all algebraically closed residue fields, then descend one element at a time. -/
theorem lift (hs : SwanSeminormal P) (f : C →+* P) :
    ∃! g : B →+* P, g.comp j = f := by
  have := reduced_of_swan hs
  let L (q : PrimeSpectrum P) := AlgebraicClosure q.asIdeal.ResidueField
  let ψ (q : PrimeSpectrum P) := (algebraMap q.asIdeal.ResidueField (L q)).comp
    (algebraMap P q.asIdeal.ResidueField)
  choose χ hχ using fun q ↦ j.exists_ringHom_comp_eq_of_isIntegral
    ((ψ q).comp f) h.integral (fun c hc ↦ RingHom.mem_ker.mpr
      (IsReduced.eq_zero _ ((h.support c hc).map _)))
  let D := ∀ q : PrimeSpectrum P, L q
  let i : P →+* D := RingHom.pi ψ
  let := i.toAlgebra
  let r : B →+* D := RingHom.pi χ
  have he : r.comp j = i.comp f := RingHom.ext fun c ↦
    funext fun q ↦ DFunLike.congr_fun (hχ q) c
  let R := integralClosure P D
  have hm (x : B) : r x ∈ R := by
    have hx := (h.integral x).map r
    rw [he] at hx
    exact RingHom.IsIntegralElem.of_comp hx
  let t : B →+* R := r.codRestrict R.toSubring hm
  have hi : Injective (algebraMap P R) := by
    intro x y hxy
    apply SwanAscent.faithful
    funext Q
    let q : PrimeSpectrum P := ⟨Q.val, Q.property⟩
    have : q.asIdeal.IsPrime := q.isPrime
    exact (algebraMap q.asIdeal.ResidueField (L q)).injective
      (congrArg (fun z : R ↦ z.val q) hxy)
  have hr : IsReduced R := isReduced_of_injective R.val Subtype.val_injective
  have ht : ∀ c, t (j c) = algebraMap P R (f c) :=
    fun c ↦ Subtype.ext (DFunLike.congr_fun he c)
  choose z hz using fun x ↦ integral_descent hi hs (t x) (h.scalar_map t f ht x)
  let g : B →+* P :=
    { toFun := z
      map_one' := hi (by rw [hz, map_one, map_one])
      map_zero' := hi (by rw [hz, map_zero, map_zero])
      map_add' := fun x y ↦ hi (by rw [hz, map_add, map_add, hz, hz])
      map_mul' := fun x y ↦ hi (by rw [hz, map_mul, map_mul, hz, hz]) }
  have hg : g.comp j = f := RingHom.ext fun c ↦ hi ((hz (j c)).trans (ht c))
  exact ⟨g, hg, fun u hu ↦ h.unique u g fun c ↦ DFunLike.congr_fun (hu.trans hg.symm) c⟩

theorem algebra_lift {A : Type} [CommRing A] [Algebra A C] [Algebra A B] [Algebra A P]
    {e : C →ₐ[A] B} (he : Subintegral e.toRingHom) (hs : SwanSeminormal P)
    (f : C →ₐ[A] P) : ∃ g : B →ₐ[A] P, ∀ c, g (e c) = f c := by
  obtain ⟨g, hg, _⟩ := he.lift hs f.toRingHom
  have hv (c : C) : g (e c) = f c := DFunLike.congr_fun hg c
  exact ⟨{g with commutes' := fun a ↦ by change g (algebraMap A B a) = _; rw
                                           [← e.commutes, hv, f.commutes]}, hv⟩

end Subintegral
end ScottishTwenty
end
