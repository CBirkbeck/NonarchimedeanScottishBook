module
public import LocalPerfectoid.Questions.Q20.LiftFamily
public import LocalPerfectoid.Questions.Q20.Cover

/-! # One scaled presentation suffices, with no integrality condition on the ordered roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {A B P ι : Type} [CommRing A] [CommRing B]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Algebra A P] (G : Type) [Group G] [Fintype G] [MulSemiringAction G P]
    [ContinuousConstSMul G P] [SMulCommClass G A P] [Algebra.IsInvariant A P G]
    (h : IsEmbedding (algebraMap A P)) [Fintype ι]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
/-- Scale the input by a common pseudo-uniformizer before descent,
then undo the scaling by taking its p-th root. -/
theorem perfectoid_of_scaled (v : PseudoUniformizerRoots p A)
    (h : ∀ b : plus A B, HasPresentation p v (parameter B (v.rootPB 0) * b))
    (w : powerBoundedSubring A)
      (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have hu (n) : IsPseudoUniformizer (v.rootPB n : A) := by
    simpa only [v.coe_rootPB] using v.isPseudoUniformizer_root n
  apply completion_of_surjective B w hw _ (hu 1) (v.rootPB_pow_dvd 1)
  let t := parameter B (v.rootPB 0)
  let u := parameter B (v.rootPB 1)
  have he : u ^ p = t := by
    have ht := v.rootPB_pow 1
    rw [pow_one] at ht
    change (algebraMap (powerBoundedSubring A) (plus A B) (v.rootPB 1)) ^ p = _
    rw [← map_pow, ht]
  have ht : IsUnit (algebraMap (plus A B) B t) := (hu 0).isUnit.map (algebraMap A B)
  have hu' : IsUnit (algebraMap (plus A B) B u) := (hu 1).isUnit.map (algebraMap A B)
  intro b
  obtain ⟨y, hy⟩ := (h b).root
  change t ^ p ∣ t * b - y ^ p at hy
  have hu'' : u ∣ y := by
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero hu').mp
    rw [he]
    exact (dvd_sub_right (dvd_mul_right _ _)).mp ((dvd_pow_self _ hp.out.ne_zero).trans hy)
  obtain ⟨z, rfl⟩ := hu''
  rw [mul_pow, he, ← mul_sub] at hy
  obtain ⟨r, hr⟩ := (pow_dvd_pow t hp.out.two_le).trans hy
  refine ⟨z, ?_⟩
  change u ^ p ∣ b - z ^ p
  rw [he]
  refine ⟨r, Subtype.ext (ht.mul_right_inj.mp ?_)⟩
  rw [sq, mul_assoc] at hr
  exact congrArg (algebraMap (plus A B) B) hr

include G h in
theorem scaled_of_evaluation (v : PseudoUniformizerRoots p A) (b : plus A B)
    (hs : SwanSeminormal B) (x : ι → P)
    {R : Type} [CommRing R] [Algebra B R] [Algebra.IsIntegral B R] [IsReduced R]
    (hinj : Function.Injective (algebraMap B R)) (e : (ι → P) →+* R)
    (he : ∀ a : A, e (fun _ ↦ algebraMap A P a) = algebraMap B R (algebraMap A B a))
    (hb : e x = algebraMap B R b.val) :
    HasPresentation p v (parameter B (v.rootPB 0) * b) := by
  obtain ⟨s, hse, _⟩ := pb_cover G h
  let t := s (v.rootPB 0)
  have ht : IsPseudoUniformizer (t : P) := by
    rw [show (t : P) = _ from hse _, v.coe_rootPB]
    exact (v.isPseudoUniformizer_root 0).map h.continuous
  let E := e.comp ((algebraMap P (ι → P)).comp (powerBoundedSubring P).subtype)
  have hE : E.comp s = (algebraMap B R).comp (algebraMap (powerBoundedSubring A) B) := by
    apply RingHom.ext
    intro a
    change e (fun _ ↦ (s a : P)) = _
    rw [hse]
    exact he a.val
  have hint : E.IsIntegralElem (e x) := by
    rw [hb]
    apply RingHom.IsIntegralElem.of_comp (f := s)
    rw [hE]
    exact RingHom.IsIntegralElem.map b.property (algebraMap B R)
  obtain ⟨y, hy, hy'⟩ := lift_family (p := p) e x hint ht t.property
  apply presentation_of_evaluation G h v _ hs y hy hinj e he
  rw [hy']
  change e ((fun _ ↦ (t : P)) * x) = algebraMap B R (algebraMap A B (v.rootPB 0 : A) * b.val)
  rw [map_mul, show (t : P) = _ from hse _, he, hb, map_mul]

include G h in
theorem scaled_of_splitting (v : PseudoUniformizerRoots p A) (b : plus A B)
    (hs : SwanSeminormal B) (x : ι → P)
    (F : A[X]) (hb : aeval b.val F = 0)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i))) :
    HasPresentation p v (parameter B (v.rootPB 0) * b) := by
  have := Algebra.IsInvariant.isIntegral A P G
  have := reduced_of_swan hs
  obtain ⟨R, _, _, _, _, hi, e, he, he'⟩ := evaluation b.val x F hb hx h.injective
  exact scaled_of_evaluation G h v b hs x hi e he he'

include G h in
/-- A finite-group perfectoid splitting cover suffices for any integral
Swan extension. The roots need not preserve an ordering and can collide. -/
theorem perfectoid_of_splitting (hs : SwanSeminormal B)
    (split : ∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → P) (F : A[X]),
      aeval b.val F = 0 ∧ F.map (algebraMap A P) = ∏ i, (X - C (x i)))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  apply perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨_, x, F, hF, hx⟩ := split b
  exact scaled_of_splitting G h v b hs x F hF hx

end ScottishTwenty.Descent
end
