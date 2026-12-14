import LocalPerfectoid.Shared.MixedSpace
import LocalPerfectoid.Shared.Descent

/-!
# A failure of gluing in mixed characteristic

Choose a power d of PQ clearing the poles of Z^(1/p) in the ambient field,
so a = d Z^(1/p) lies in the original ring. On each chart either d becomes
invertible or a vanishes. Glue a/d on the outer charts and zero on the inner
charts. Compatibility on overlaps follows by cancelling d whenever at least
one chart is outer. A global solution would put Z^(1/p) in the original ring.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.Sparse

namespace LocalPerfectoid.ScottishBook

set_option maxHeartbeats 1600000

section Glue

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

omit [IsTateRing A] in
theorem section_alternative (P : PairOfDefinition A) (B : Subring A)
    (hb : ∀ ⦃x⦄, x ∈ B → IsPowerBounded x) (c : RationalChart A)
    (a d : A) (h : c.ι P a = 0 ∨ IsUnit (c.ι P d)) :
    let f := (toPresentationLimit (P := P) B (spaBasicOpen B c.nums c.den)).hom.val
    f a = 0 ∨ IsUnit (f d) := by
  let q : P.Presentation := ⟨c.nums,c.den,c.hden P⟩
  have ho : IsOpen (Ideal.span (q.num : Set A) : Set A) := by simp [q,c.span]
  let e := presentationLimitRationalIso B hb q ho
  dsimp only
  rw [← toCompletionLocObjHom_comp_presentationLimitRationalIso_inv B hb q ho]
  change e.inv.hom.val (c.ι P a) = 0 ∨ IsUnit (e.inv.hom.val (c.ι P d))
  rcases h with h|h
  · left
    rw [h]
    exact map_zero e.inv.hom.val
  · exact Or.inr (h.map _)

omit [IsTateRing A] in
theorem divides_of_sheaf (P : PairOfDefinition A) (B : Subring A)
    (hb : ∀ ⦃x⦄, x ∈ B → IsPowerBounded x) {ι : Type}
    (U : ι → Opens ↥(spa B)) (hcov : ⨆ i, U i = ⊤) (a d : A)
    (halt : ∀ i, let f := (toPresentationLimit (P := P) B (U i)).hom.val
                 f a = 0 ∨ IsUnit (f d))
    (h : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa B))
      (presentationLimitPresheaf P B)) : d ∣ a := by
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa B))
      (presentationLimitPresheaf P B ⋙ TopCommRingCat.isCompleteSeparated.ι) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
  have hS := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _root_.TopCommRingCat) hO)
  have hc := (Opens.coversTop_iff ↥(spa B) U).mpr hcov
  have hglue := (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P
    (fun i ↦ (le_top : U i ≤ ⊤))).mp
    (hS.isSheafFor _ (by
      change Sieve.ofArrows U (fun i ↦ homOfLE (le_top : U i ≤ ⊤)) ∈
        (Opens.grothendieckTopology ↥(spa B)) ⊤
      rw [Sieve.ofArrows_eq_ofObjects isTerminalTop]
      exact hc ⊤))
  let f := fun V ↦ (toPresentationLimit (P := P) B V).hom.val
  let r := fun {V W : Opens ↥(spa B)} (h : W ≤ V) ↦ (presentationLimitMap (P := P) h).hom.val
  have hr {V W : Opens ↥(spa B)} (h : W ≤ V) (x : A) : r h (f V x) = f W x := by
    exact congrArg (fun φ ↦ φ.hom.val x) (toPresentationLimit_comp_presentationLimitMap
      (P := P) B h)
  have hl (i : ι) : ∃ y : presentationLimit (P := P) B (U i),
      f (U i) d * y = f (U i) a ∧ (¬IsUnit (f (U i) d) → y = 0) := by
    rcases halt i with ha|hd
    · exact ⟨0,(mul_zero _).trans ha.symm,fun _ ↦ rfl⟩
    · exact ⟨↑hd.unit⁻¹ * f (U i) a,Units.mul_inv_cancel_left hd.unit _,fun hn ↦ absurd hd hn⟩
  choose y hy hy' using hl
  have hel (i : ι) {W : Opens ↥(spa B)} (hW : W ≤ U i) :
      f W d * r hW (y i) = f W a := by
    rw [← hr hW d,← map_mul,hy,hr]
  obtain ⟨z,hz,_⟩ := hglue y (by
    intro i j
    let W := U i ⊓ U j
    have hi : W ≤ U i := inf_le_left
    have hj : W ≤ U j := inf_le_right
    by_cases hu : IsUnit (f W d)
    · exact hu.mul_left_cancel ((hel i hi).trans (hel j hj).symm)
    have hy0 (k : ι) (hk : W ≤ U k) : y k = 0 := hy' k fun ht ↦
      hu ((hr hk d) ▸ ht.map (r hk))
    rw [hy0 i hi,hy0 j hj,map_zero,map_zero])
  have he : f ⊤ d * z = f ⊤ a := (hglue (fun i ↦ f (U i) a) (by
    intro i j
    exact (hr inf_le_left a).trans (hr inf_le_right a).symm)).unique
    (fun i ↦ by
      rw [map_mul,hz,show (presentationLimitMap (P := P) (le_top : U i ≤ ⊤)).hom.val
        (f ⊤ d) = f (U i) d from hr le_top d,hy])
    (fun i ↦ hr le_top a)
  let e := presentationLimitTopIso (P := P) B hb
  have e' (x : A) : e.hom.hom.val (f ⊤ x) = x := e.inv_hom_id_apply x
  exact ⟨e.hom.hom.val z,by rw [← e' a,← he,map_mul,e']; rfl⟩

theorem not_sheaf_of_missing (P : PairOfDefinition A) (a d : A) (hna : ¬d ∣ a)
    {ι : Type} (c : ι → RationalChart A)
    (hcov : spa (powerBoundedSubring A) =
      ⋃ i, rationalSubset (powerBoundedSubring A) (c i).nums (c i).den)
    (hloc : ∀ i, (c i).ι P a = 0 ∨ IsUnit ((c i).ι P d)) :
    ¬ Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring A)))
      (presentationLimitPresheaf P (powerBoundedSubring A)) := by
  let B := powerBoundedSubring A
  let U := fun i ↦ spaBasicOpen B (c i).nums (c i).den
  have hb : ∀ ⦃x⦄, x ∈ B → IsPowerBounded x := fun _ hx ↦ mem_powerBoundedSubring.mp hx
  have hc : ⨆ i, U i = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_of_mem_of_subset x.property hcov.le)
    exact Opens.mem_iSup.mpr ⟨i,mem_spaBasicOpen.mpr hi⟩
  exact fun hs ↦ hna (divides_of_sheaf P B hb U hc a d
    (fun i ↦ section_alternative P B hb (c i) a d (hloc i)) hs)

end Glue

section SparseModel

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]
  {A : Coords F p} (M : A.MixedModel)

include M in
theorem missing_fraction :
    ∃ (a : A.ring) (n : ℕ) (t : Term F), A.allowed t ∧ 0 < t.d ∧
      (a:F) = A.value t ∧ ¬ (A.elP * A.elQ)^n ∣ a := by
  have h0 : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have h1 : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have hp : 0 < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hd := inv_pos.mpr hp
  obtain ⟨n,hn⟩ := clear_pole (Fact.out : p.Prime).two_le (inv_degree p) hd h0 h0
  rw [zero_add] at hn
  let t : Term F := ⟨1,n,n,0,0,(p:ℚ)⁻¹⟩
  have ht : A.allowed t := ⟨A.K.one_mem,hn,hn⟩
  let a : A.ring := ⟨A.value t,A.polynomials.le_topologicalClosure (A.finite_term ht)⟩
  refine ⟨a,n,t,ht,hd,rfl,?_⟩
  rintro ⟨y,hy⟩
  apply A.root_not_mem M.gauss
  have he : A.Z.val (p:ℚ)⁻¹ = (y:F) := by
    apply mul_left_cancel₀ (pow_ne_zero n (mul_ne_zero (A.P.ne_zero h1) (A.Q.ne_zero h1)))
    have hy' := congrArg A.ring.subtype hy
    simp only [map_mul,map_pow,Subring.subtype_apply,Coords.coe_elP,Coords.coe_elQ] at hy'
    rw [← hy']
    simp only [a,t,Coords.value,Coords.coeff,Powers.zero,Powers.val_natCast,one_mul,mul_one,mul_pow]
  rw [he]
  exact y.property

variable [IsUltrametricDist F] [CompleteSpace F] [IsTateRing A.ring]

theorem mixed_chart_alternative (P : PairOfDefinition A.ring)
    (a : A.ring) (n : ℕ) (t : Term F) (ht : A.allowed t) (hd : 0 < t.d)
    (he : (a:F) = A.value t) (i : CoverData.Index) :
    (M.data.chart i).ι P a = 0 ∨ IsUnit ((M.data.chart i).ι P ((A.elP*A.elQ)^n)) := by
  rcases i with s|s|⟨s,u⟩
  · left
    let c := M.data.innerP s
    have hu := c.isUnit_ι P
    obtain ⟨hb,hx⟩ := M.data.innerP_bounds s (c.ι P) hu (c.isPowerBounded_fraction P)
    have hn := M.data.nil_of_bound (c.ι P) (c.continuous_ι P) M.nil_unitW hb
    obtain ⟨hp,hx'⟩ := M.fraction_unscale (c.ι P) A.elP (A.elX s) hu hx
    have hn' := M.unscale_nil (c.ι P) (c.continuous_ι P) A.elP hn
    exact A.vanish_P_mixed M s (c.ι P) (c.continuous_ι P) hp hn' hx' ht hd a he
  · left
    let c := M.data.innerQ s
    have hu := c.isUnit_ι P
    obtain ⟨hb,hy⟩ := M.data.innerQ_bounds s (c.ι P) hu (c.isPowerBounded_fraction P)
    have hn := M.data.nil_of_bound (c.ι P) (c.continuous_ι P) M.nil_unitW hb
    obtain ⟨hp,hy'⟩ := M.fraction_unscale (c.ι P) A.elQ (A.elY s) hu hy
    have hn' := M.unscale_nil (c.ι P) (c.continuous_ι P) A.elQ hn
    exact A.vanish_Q_mixed M s (c.ι P) (c.continuous_ι P) hp hn' hy' ht hd a he
  · right
    let c := M.data.outer s u
    obtain ⟨hp₀,hq₀,hx₀,hy₀⟩ :=
      M.data.outer_bounds s u (c.ι P) (c.isUnit_ι P) (c.isPowerBounded_fraction P)
    obtain ⟨hp,-⟩ := M.fraction_unscale (c.ι P) A.elP (A.elX s) hp₀ hx₀
    obtain ⟨hq,-⟩ := M.fraction_unscale (c.ι P) A.elQ (A.elY u) hq₀ hy₀
    rw [map_pow,map_mul]
    exact (hp.mul hq).pow _

include M in
theorem mixed_not_sheaf [CompleteSpace A.ring] (P : PairOfDefinition A.ring) :
    ¬ Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring A.ring)))
      (presentationLimitPresheaf P (powerBoundedSubring A.ring)) := by
  obtain ⟨a,n,t,ht,hd,he,hna⟩ := missing_fraction M
  exact not_sheaf_of_missing P a _ hna _ M.cover (mixed_chart_alternative M P a n t ht hd he)

end SparseModel

/-- The uniform rational-cover conclusion over a specified normed field. -/
def MixedObstructionOver (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharZero R)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (σ : K →+* R), Isometry σ ∧ IsUniform R ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    ¬ IsStablyUniform R ∧ ¬ IsSheafyRing R ∧
    ∀ P : PairOfDefinition R, MixedCovered p σ P ∧
      ¬ Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring R)))
        (presentationLimitPresheaf P (powerBoundedSubring R))

/-- The uniform rational-cover counterexample over an algebraically closed
ultrametric field of characteristic zero with p topologically nilpotent. -/
theorem problem2_mixed_obstruction_over (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    (hp : ‖(p : K)‖ < 1) : MixedObstructionOver p K := by
  obtain ⟨F,_,_,_,_,A,M,σ,hσ,hK,h⟩ := exists_mixed_perfectoid_comparisons p K hp
  have := A.tate M.param
  have := A.complete
  let j := σ.codRestrict A.ring (fun a ↦ A.scalar_mem (hK a))
  have hj : Isometry j := Isometry.of_dist_eq fun a b ↦ hσ.dist_eq a b
  let e := (Fintype.equivFinOfCardEq CoverData.card_index).symm
  have hs : ¬IsSheafyRing A.ring := by
    intro hS
    obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A.ring)
    exact mixed_not_sheaf M P (isSheaf_presentationLimitPresheaf_of_isSheafyRing P
      (isRingOfIntegralElements_powerBoundedSubring A.ring) P.le_powerBoundedSubring hS)
  refine ⟨A.ring,inferInstance,inferInstance,A.ring.subtype.charZero,inferInstance,
    inferInstance,inferInstance,j,hj,A.uniform M.param,M.not_any_prime,?_,
    fun _ ↦ hs isSheafyRing_of_isStablyUniform,hs,fun P ↦ ⟨?_,mixed_not_sheaf M P⟩⟩
  · exact Set.ne_empty_iff_nonempty.mp fun he =>
      (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial A.ring))
        ((spa_eq_empty_iff_subsingleton _
          (isRingOfIntegralElements_powerBoundedSubring A.ring)).mp he)
  let c := M.data.chart ∘ e
  let B := powerBoundedSubring A.ring
  refine ⟨isPreAdic_presentationLimitPreAdicSpace P B
    (isRingOfIntegralElements_powerBoundedSubring A.ring).isPowerBounded_of_mem
    P.le_powerBoundedSubring,fun i ↦ spaBasicOpen B (c i).nums (c i).den,?_,?_,?_⟩
  · apply eq_top_iff.mpr
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_of_mem_of_subset x.property M.cover.le)
    refine Opens.mem_iSup.mpr ⟨e.symm i,mem_spaBasicOpen.mpr ?_⟩
    simpa only [c,Function.comp_apply,e.apply_symm_apply] using hi
  · intro i
    apply spaBasicOpen_mem_spaRationalOpens
    simp [(c i).span]
  · rintro i ⟨x,hx⟩
    exact mixed_model_of_ratLoc j hj.continuous P (c i).nums (c i).den (c i).span
      ((c i).hden P) (M.perfectoid_charts h P (e i)) x hx

/-- Over the p-adic complex numbers a uniformly normed domain can have
perfectoid rational charts and still fail the sheaf condition. -/
theorem problem2_mixed_obstruction (p : ℕ) [Fact p.Prime] : MixedObstructionOver p ℂ_[p] :=
  problem2_mixed_obstruction_over p ℂ_[p] (norm_p_Complex_lt_one p)

theorem problem2_obstruction_C2 : MixedObstructionOver 2 ℂ_[2] := problem2_mixed_obstruction 2

end LocalPerfectoid.ScottishBook
