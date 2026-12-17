module

public import LocalPerfectoid.Questions.Q20.Double
public import LocalPerfectoid.Questions.Q20.SwanObject
public import LocalPerfectoid.Questions.Q20.UniversalSwan

/-! # Seminormalization of a double along an arbitrary ideal -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double

variable (A : Type) [CommRing A] {R : Type} [CommRing R] [Algebra A R] (J : Ideal R)

/-- Forget the infinitesimal thickening of the locus where the two copies agree. -/
def toRadical : ring A J →ₐ[A] ring A J.radical :=
  Subalgebra.inclusion (fun _ hx ↦ (mem A J.radical).mpr (Ideal.le_radical ((mem A J).mp hx)))

lemma toRadical_injective : Function.Injective (toRadical A J) :=
  Subalgebra.inclusion_injective _

/-- On one branch the new element is a scalar. The difference from the scalar
on the other branch has a positive power in the original ring, killing the
difference from the first scalar. -/
private lemma power_data (x : ring A J.radical) :
    ∃ a b s : ring A J, ∃ N : ℕ, 0 < N ∧
      (x - toRadical A J b) ^ N = toRadical A J s ∧
      toRadical A J s * x = toRadical A J (s * a) := by
  obtain ⟨n, h⟩ := (mem A J.radical).mp x.property
  let d := x.val.1 - x.val.2
  have hd : d ^ (n + 1) ∈ J := by
    rw [pow_succ]
    exact J.mul_mem_right _ h
  let a : ring A J := ⟨(x.val.1, x.val.1), (mem A J).mpr (by simp)⟩
  let b : ring A J := ⟨(x.val.2, x.val.2), (mem A J).mpr (by simp)⟩
  let s : ring A J := ⟨(d ^ (n + 1), 0), (mem A J).mpr (by simpa using hd)⟩
  refine ⟨a, b, s, n + 1, Nat.succ_pos _, Subtype.ext (Prod.ext rfl ?_), Subtype.ext
    (Prod.ext rfl ?_)⟩
  · change (x.val.2 - x.val.2) ^ (n + 1) = 0
    simp
  · change 0 * x.val.2 = 0 * x.val.1
    simp

theorem subintegral : Subintegral (toRadical A J).toRingHom := by
  refine ⟨?_, fun c hc ↦ ?_, ?_⟩
  · intro x
    let := (toRadical A J).toRingHom.toAlgebra
    obtain ⟨_, b, s, N, hN, he, _⟩ := power_data A J x
    have hi : IsIntegral (ring A J) (x - toRadical A J b) := by
      apply IsIntegral.of_pow hN
      rw [he]
      exact isIntegral_algebraMap
    exact (sub_add_cancel x (toRadical A J b)) ▸
      (hi.add (show IsIntegral (ring A J) (toRadical A J b) from isIntegral_algebraMap))
  · have hz := toRadical_injective A J (show toRadical A J c = toRadical A J 0 from
      hc.trans (map_zero _).symm)
    rw [hz]
    exact ⟨1, pow_one _⟩
  · intro q hq x
    obtain ⟨a, b, s, N, _, he, hx⟩ := power_data A J x
    by_cases hs : s ∈ q
    · refine ⟨1, b, hq.one_notMem, N, ?_⟩
      rw [map_one, one_mul]
      exact he.symm ▸ Ideal.mem_map_of_mem (toRadical A J).toRingHom hs
    · refine ⟨s, s * a, hs, ?_⟩
      rw [show (toRadical A J).toRingHom s * x = (toRadical A J).toRingHom (s * a) from hx,
        sub_self]
      exact Ideal.zero_mem _

theorem swan_radical (hs : SwanSeminormal R) : SwanSeminormal (ring A J.radical) :=
  swan A J.radical hs (Ideal.radical_isRadical _)

theorem radical_universal {P : Type} [CommRing P] (hs : SwanSeminormal P)
    (f : ring A J →+* P) :
    ∃! g : ring A J.radical →+* P, g.comp (toRadical A J).toRingHom = f :=
  (subintegral A J).lift hs f

/-- Any two subintegral maps to Swan rings give the same seminormalization,
compatibly with any fixed base algebra. -/
private theorem compare {C E F : Type} [CommRing C] [CommRing E] [CommRing F]
    [Algebra A C] [Algebra A E] [Algebra A F] {i : C →ₐ[A] E} {j : C →ₐ[A] F}
    (hi : Subintegral i.toRingHom) (hj : Subintegral j.toRingHom)
    (he : SwanSeminormal E) (hf : SwanSeminormal F) :
    ∃ e : E ≃ₐ[A] F, ∀ c, e (i c) = j c := by
  have : IsReduced E := reduced_of_swan he
  have : IsReduced F := reduced_of_swan hf
  obtain ⟨u, hu⟩ := Subintegral.algebra_lift hi hf j
  obtain ⟨v, hv⟩ := Subintegral.algebra_lift hj he i
  have huv : u.comp v = AlgHom.id A F := by
    apply AlgHom.toRingHom_injective
    apply hj.unique
    intro c
    change u (v (j c)) = j c
    rw [hv, hu]
  have hvu : v.comp u = AlgHom.id A E := by
    apply AlgHom.toRingHom_injective
    apply hi.unique
    intro c
    change v (u (i c)) = i c
    rw [hu, hv]
  exact ⟨AlgEquiv.ofAlgHom u v huv hvu, hu⟩

private theorem compare_object {C F : Type} [CommRing C] [CommRing F]
    [Algebra A C] [Algebra A F] {j : C →ₐ[A] F}
    (hj : Subintegral j.toRingHom) (hf : SwanSeminormal F) :
    let S := ↥(SwanObject.ring C)
    letI : Algebra A S := ((algebraMap C S).comp (algebraMap A C)).toAlgebra
    ∃ e : S ≃ₐ[A] F, ∀ c : C, e (algebraMap C S c) = j c := by
  let S := ↥(SwanObject.ring C)
  let : Algebra A S := ((algebraMap C S).comp (algebraMap A C)).toAlgebra
  let i : C →ₐ[A] S := { algebraMap C S with commutes' := fun _ ↦ rfl }
  exact compare A (i := i) (j := j) (SwanObject.subintegral C) hj (SwanObject.swan C) hf

/-- Over a Swan ring the seminormalization of the double along J is the
double along the reduced closed subscheme. No finiteness hypothesis on J. -/
theorem swanObject_equiv (hs : SwanSeminormal R) :
    let C := ↥(ring A J)
    let S := ↥(SwanObject.ring C)
    letI : Algebra A S := ((algebraMap C S).comp (algebraMap A C)).toAlgebra
    ∃ e : S ≃ₐ[A] ring A J.radical, ∀ c : C, e (algebraMap C S c) = toRadical A J c :=
  compare_object A (j := toRadical A J) (subintegral A J) (swan_radical A J hs)

end ScottishTwenty.Ordinary.Double
end
