module

public import LocalPerfectoid.Questions.Q02.DenseGraph
public import LocalPerfectoid.Questions.Q02.LaurentRecovery

/-!
# Reducing the Laurent cover tests to dense families

All analytic operations on the series are in the Gauss model.
The conclusion uses the original Huber topology and the actual
weightedMap of the restricted subrings.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open TauCeti.Huber MvPowerSeries

section Algebra

variable {E F E' F' : Type*} [CommRing E] [CommRing F] [CommRing E'] [CommRing F']

private theorem reflect_dvd (e : E ≃+* E') {a b : E} (h : e a ∣ e b) : a ∣ b := by
  simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm h

/-- A convenient criterion to pass between two presentations of the
same graph quotient. -/
private theorem transport {φ : E →+* F} {ψ : E' →+* F'} {u : E} {v : F}
    (a : E ≃+* E') (b : F ≃+* F') (comm : ∀ x, ψ (a x) = b (φ x)) (he : φ u = v)
    (hb : Function.Bijective (Square.reduce ψ
      (show ψ (a u) = b v by rw [comm, he]))) :
    Function.Bijective (Square.reduce φ he) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Square.reduce_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    apply reflect_dvd a
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply hb.1
    rw [map_zero, Square.reduce_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      comm]
    exact map_dvd b hx
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hb.2 (Ideal.Quotient.mk _ (b y))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨x, rfl⟩ := a.surjective x
    rw [Square.reduce_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, comm, ← map_sub] at hx
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Square.reduce_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact reflect_dvd b hx

end Algebra

variable {R T : Type*} [NormedCommRing R] [NormedCommRing T]
  [IsUltrametricDist R] [IsUltrametricDist T]

def gauss (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    Restricted R ≃+* Series R := restrictedMvPowerSeriesGaussEquiv

def onSeries {φ : R →+* T} (hc : Continuous φ) : Series R →+* Series T :=
  (gauss T).toRingHom.comp ((extend hc).comp (gauss R).symm.toRingHom)

theorem onSeries_comm {φ : R →+* T} (hc : Continuous φ) (x : Restricted R) :
    onSeries hc (gauss R x) = gauss T (extend hc x) := by
  simp [onSeries]

theorem onSeries_bound {φ : R →+* T} (hc : Continuous φ) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (x : Series R) : ‖onSeries hc x‖ ≤ ‖x‖ := by
  obtain ⟨x, rfl⟩ := (gauss R).surjective x
  rw [onSeries_comm]
  obtain ⟨i, hi⟩ := exists_norm_coeff_eq_norm (gauss T (extend hc x))
  rw [← hi]
  have hn := norm_coeff_le_norm (gauss R x) i
  rw [gauss, coe_restrictedMvPowerSeriesGaussEquiv] at hn
  rw [gauss, coe_restrictedMvPowerSeriesGaussEquiv, coeff_extend]
  exact (hφ _).trans hn

variable [CompleteSpace R] [CompleteSpace T]

/-- The only finite hypotheses here are a controlled lift, an algebraic
kernel test and stability of the chosen families. In particular no estimate
on the inverse in a completed quotient is assumed. -/
theorem comparison {φ : R →+* T} (hc : Continuous φ) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hR : IsPowMul (norm : R → ℝ)) (hT : IsPowMul (norm : T → ℝ))
    (t s : R) (h : t = 1 ∨ s = 1)
    {X : AddSubgroup (Series R)} {Y : AddSubgroup (Series T)}
    (H : Reduction (onSeries hc) (gauss R (relation t s))
      (gauss T (relation (φ t) (φ s))) X Y)
    {u : Restricted R} {v : Restricted T} (hu : u = relation t s) (he : extend hc u = v) :
    Function.Bijective (Square.reduce (extend hc) he) := by
  subst u v
  have ha : IsClosed (Ideal.span {gauss R (relation t s)} : Set (Series R)) := by
    have hh := graph_antilipschitz (fun a ↦ hR a (by decide)) t s h _ (relation_coe t s)
    have heq : (Ideal.span {gauss R (relation t s)} : Set (Series R)) =
        Set.range (fun x ↦ gauss R (relation t s) * x) := by
      ext x
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_range]
      exact exists_congr (fun y ↦ eq_comm)
    rw [heq]
    exact hh.isClosed_range (uniformContinuous_of_continuousAt_zero (AddMonoidHom.mulLeft _)
      (continuous_const.mul continuous_id).continuousAt)
  have h' : φ t = 1 ∨ φ s = 1 := by rcases h with rfl | rfl <;> simp
  have hv : ∀ y, ‖y‖ ≤ ‖gauss T (relation (φ t) (φ s)) * y‖ :=
    graph_bound (fun a ↦ hT a (by decide)) _ _ h' _ (relation_coe _ _)
  have hψ : Continuous (onSeries hc) :=
    continuous_restrictedMvPowerSeriesGaussEquiv.comp
      ((continuous_weightedMap hc _ _ (fun _ ↦ by simp)).comp
        continuous_restrictedMvPowerSeriesGaussEquiv_symm)
  have hψ' := onSeries_bound hc hφ
  apply transport (gauss R) (gauss T) (onSeries_comm hc)
  rw [← extend_relation hc t s] at H hv
  exact ⟨H.injective hψ' ha (onSeries_comm hc _),
    H.surjective hψ hψ' hv (onSeries_comm hc _)⟩

section Tests

variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  {S : Square A B C D} (H : S.Strict)

omit [CompleteSpace B] in
/-- The annulus comparison at a cut u, using only a reduction on dense families. -/
theorem Square.Strict.annulus_of_reduction (hC : IsPowMul (norm : C → ℝ))
    (hD : IsPowMul (norm : D → ℝ)) (hg : ∀ x, ‖S.g x‖ ≤ ‖x‖)
    (u : A) {X : AddSubgroup (Series C)} {Y : AddSubgroup (Series D)}
    (red : Reduction (onSeries H.cg) (gauss C (relation (S.r u) 1))
      (gauss D (relation (S.g (S.r u)) 1)) X Y) : H.annulusTest u := by
  apply comparison H.cg hg hC hD (S.r u) 1 (Or.inr rfl) (X := X) (Y := Y) _
    _ (H.adjoin.comm (relation u 1)).symm
  · rwa [map_one]
  · change extend H.cr (relation u 1) = _
    rw [extend_relation, map_one]

omit [CompleteSpace C] in
/-- The disc comparison uses the other graph equation. -/
theorem Square.Strict.disc_of_reduction (hB : IsPowMul (norm : B → ℝ))
    (hD : IsPowMul (norm : D → ℝ)) (hf : ∀ x, ‖S.f x‖ ≤ ‖x‖)
    (u : A) {X : AddSubgroup (Series B)} {Y : AddSubgroup (Series D)}
    (red : Reduction (onSeries H.cf) (gauss B (relation 1 (S.l u)))
      (gauss D (relation 1 (S.f (S.l u)))) X Y) : H.discTest u := by
  apply comparison H.cf hf hB hD 1 (S.l u) (Or.inl rfl) (X := X) (Y := Y) _
    (u := H.adjoin.l (relation 1 u)) _ rfl
  · rwa [map_one]
  · change extend H.cl (relation 1 u) = _
    rw [extend_relation, map_one]

end Tests
end ScottishBook.Question02.Graph
end
end
