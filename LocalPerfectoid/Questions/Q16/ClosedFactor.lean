module

public import LocalPerfectoid.Questions.Q16.Tietze
public import LocalPerfectoid.Questions.Q16.PerfectoidSite

/-! # Factorization through a closed profinite subchart of an adic space

This computation uses actual maps of adic spaces. The test need not be
reduced. A function vanishing on the image can be cut down to arbitrarily
small norm using clopen idempotents whose images are units.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.ProfiniteChart

open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory
open scoped Classical

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [CompleteSpace R] [T0Space R] [IsHuberRing R]
    {P : TauCeti.Huber.Pair R} {hP : IsSheafyForEveryPresentation P.plus}

theorem maps_vanish (f : ofPair P hP ⟶ chart F p T) (g : C(T, F))
    (hg : ∀ x, g ((points F p T).symm (f.hom.base x)) = 0) :
    (ofPairHomEquiv (sheafy F p T) hP f).toRingHom g = 0 := by
  let φ := ofPairHomEquiv (sheafy F p T) hP f
  have hφ (x : spa P.plus) : φ.spaComap x = point ((points F p T).symm
      (f.hom.base ((ofPairHomeomorph P hP).symm x))) := by
    have h := comapOfPair_base_ofPairHomeomorph_symm (sheafy F p T) hP φ x
    dsimp only [φ] at h
    rw [comapOfPair_ofPairHomEquiv] at h
    apply (ofPairHomeomorph _ (sheafy F p T)).symm.injective
    rw [← h]
    exact ((points F p T).apply_symm_apply _).symm
  have : IsHenselian R := isHenselian_of_completeSpace
  let V := φ.toRingHom ⁻¹' {φ.toRingHom g}
  have hc : IsClosed V := isClosed_singleton.preimage φ.continuous_toRingHom
  suffices hh : 0 ∈ closure V by
    rw [hc.closure_eq] at hh
    change φ.toRingHom 0 = φ.toRingHom g at hh
    exact hh.symm.trans (map_zero _)
  rw [Metric.mem_closure_iff]
  intro ε he
  let U := g ⁻¹' Metric.closedBall 0 (ε / 2)
  have hu : IsClopen U := (IsUltrametricDist.isClopen_closedBall _
    (half_pos he).ne').preimage g.continuous
  have hm (x) : (points F p T).symm (f.hom.base x) ∈ U := by
    change g _ ∈ Metric.closedBall _ _
    rw [hg]
    exact Metric.mem_closedBall_self (half_pos he).le
  have hunit : IsUnit (φ.toRingHom (chi F hu)) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp _ P.isRingOfIntegralElements _).mpr
    intro v hv
    suffices hh : chi F hu ∉ (φ.spaComap ⟨v, hv⟩).val.supp by
      rw [Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at hh
      exact hh
    rw [hφ, point_mem_supp, chi_apply, ite_eq_left (hm _)]
    exact one_ne_zero
  refine ⟨g * chi F hu, ?_, ?_⟩
  · change φ.toRingHom _ = φ.toRingHom g
    apply hunit.mul_right_cancel
    rw [← map_mul, mul_assoc, chi_mul, map_mul]
  · rw [dist_zero_left]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr ?_) (half_lt_self he)
    intro t
    rw [mul_apply, chi_apply]
    split
    · rename_i ht
      simpa using (show g t ∈ Metric.closedBall 0 (ε / 2) from ht)
    · simp [(half_pos he).le]

variable {S : Type} [TopologicalSpace S] [CompactSpace S] (i : C(S, T))
    (hi : Function.Injective i)
include hi

omit hi [T2Space T] [TotallyDisconnectedSpace T] in
theorem mono_restriction (hs : Function.Surjective (pull F i).toRingHom)
    (a b : ofPair P hP ⟶ chart F p S)
    (h : a ≫ ProfiniteChart.map F p i = b ≫ ProfiniteChart.map F p i) :
    a = b := by
  apply (ofPairHomEquiv (sheafy F p S) hP).injective
  have he := congrArg (ofPairHomEquiv (sheafy F p T) hP) h
  rw [ofPairHomEquiv_comp (sheafy F p T) (sheafy F p S) hP,
    ofPairHomEquiv_comp (sheafy F p T) (sheafy F p S) hP,
    ProfiniteChart.map, ofPairHomEquiv_comapOfPair] at he
  apply Pair.Hom.ext
  apply RingHom.ext
  intro g
  obtain ⟨t, rfl⟩ := hs g
  have hh := congrArg (fun ψ ↦ ψ.toRingHom t) he
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp] at hh
  exact hh

theorem closed_factor (f : ofPair P hP ⟶ chart F p T)
    (hf : ∀ x, (points F p T).symm (f.hom.base x) ∈ Set.range i) :
    ∃! g : ofPair P hP ⟶ chart F p S, g ≫ ProfiniteChart.map F p i = f := by
  let φ := ofPairHomEquiv (sheafy F p T) hP f
  have hker : RingHom.ker (pull F i).toRingHom ≤ RingHom.ker φ.toRingHom := by
    intro a ha
    apply maps_vanish F p f
    intro x
    obtain ⟨z, hz⟩ := hf x
    rw [← hz]
    exact DFunLike.congr_fun (RingHom.mem_ker.mp ha) z
  let α := (pull F i).toRingHom.liftOfSurjective (pull_surjective F i hi) ⟨φ.toRingHom, hker⟩
  have e (a) : α ((pull F i).toRingHom a) = φ.toRingHom a :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  let ψ : Pair.Hom (pair C(S, F)) P := {
    toRingHom := α
    continuous_toRingHom := by
      apply ((pull_open F i hi).isQuotientMap (pull F i).continuous_toRingHom
        (pull_surjective F i hi)).continuous_iff.mpr
      rw [show α ∘ (pull F i).toRingHom = φ.toRingHom from funext e]
      exact φ.continuous_toRingHom
    map_mem_plus u hu := by
      obtain ⟨a, ha, rfl⟩ := pull_integral F i hi hu
      rw [e]
      exact φ.map_mem_plus a ha }
  let g := comapOfPair (sheafy F p S) hP ψ
  have he : g ≫ ProfiniteChart.map F p i = f := by
    apply (ofPairHomEquiv (sheafy F p T) hP).injective
    unfold g
    rw [ofPairHomEquiv_comp (sheafy F p T) (sheafy F p S) hP, ProfiniteChart.map,
      ofPairHomEquiv_comapOfPair, ofPairHomEquiv_comapOfPair]
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp]
    exact RingHom.ext e
  exact ⟨g, he, fun g' hg' ↦ mono_restriction F p i (pull_surjective F i hi) _ _
    (hg'.trans he.symm)⟩

end ScottishSixteen.ProfiniteChart
end
