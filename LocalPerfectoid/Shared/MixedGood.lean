module

public import LocalPerfectoid.Shared.Good
public import LocalPerfectoid.Shared.MixedFrobenius

/-!
# Compatible roots on all eight mixed-characteristic charts

Every degree-zero monomial has exact compatible roots in the sparse algebra,
since the two defining cones are preserved by division of exponents by p.
The only correction factors in the chart coordinates are units of norm one
whose inverses also have norm one.
-/

public section
namespace LocalPerfectoid.Sparse.Coords.MixedModel

open TauCeti.Huber LocalPerfectoid.ScottishBook.Step

variable {F : Type} [NontriviallyNormedField F] {p : ℕ} [Fact p.Prime]
    {A : Coords F p} (M : A.MixedModel)
    [IsUltrametricDist F] [CompleteSpace F] [IsTateRing A.ring]

omit [IsUltrametricDist F] [CompleteSpace F] in
include M in
private theorem good_term (a : A.ring) (t : Term F) (ht : A.allowed t)
    (hd : t.d = 0) (hv : A.value t = (a : F)) : Good p a := by
  let I := {t : Term F // A.allowed t ∧ t.d = 0}
  let v : I → A.ring := fun t ↦
    ⟨A.value t.val, A.polynomials.le_topologicalClosure (A.finite_term t.property.1)⟩
  have step (x : I) : ∃ y : I, v y ^ p = v x := by
    obtain ⟨s,hs,hsd⟩ := x
    obtain ⟨hc,hm,hn,hi,hj,hz⟩ := A.allowed_grid (Fact.out : p.Prime).two_le hs
    obtain ⟨b,hb,hbp⟩ := M.roots _ hc
    let u : Term F := ⟨b,s.m/p,s.n/p,s.i/p,s.j/p,s.d/p⟩
    have hu : u.d = 0 := by simp [u,hsd]
    have ha : A.allowed u := by
      have had := hs.2
      rw [hsd] at had
      exact ⟨hb,by rw [hu]; exact ⟨had.1.divide_zero,had.2.divide_zero⟩⟩
    refine ⟨⟨u,ha,hu⟩,Subtype.ext ?_⟩
    change A.value u ^ p = A.value s
    simp only [value,coeff,u,mul_pow,hbp,A.P.divide_pow hm,A.Q.divide_pow hn,
      A.X.divide_pow hi,A.Y.divide_pow hj,A.Z.divide_pow hz.inGrid]
  choose r hr using step
  let seq : ℕ → I := Nat.rec (motive := fun _ ↦ I) ⟨t,ht,hd⟩ (fun _ y ↦ r y)
  exact good_of_roots (v ∘ seq) (Subtype.ext hv) (fun n ↦ hr (seq n))

omit [IsUltrametricDist F] [CompleteSpace F] in
include M in
private theorem good_scalar (a : A.ring) (ha : (a : F) ∈ A.K) :
    Good p a := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have h := Mem.cone hz hz (by simp) (by simp)
  exact M.good_term a ⟨a,0,0,0,0,0⟩ ⟨ha,h,h⟩ rfl (by simp [value,coeff,Powers.zero])

omit [IsUltrametricDist F] [CompleteSpace F] in
include M in
private theorem good_axes :
    Good p A.elP ∧ Good p A.elQ ∧ (∀ s, Good p (A.elX s)) ∧ (∀ s, Good p (A.elY s)) := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have hu : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have h0 := Mem.cone hz hz (by simp) (by simp)
  have h1 := Mem.cone hu hz (by decide) (by decide)
  have h (s : Bool) := Mem.cone hu (sign_grid p s) (by cases s <;> decide)
    (by cases s <;> decide)
  refine ⟨M.good_term _ ⟨1,1,0,0,0,0⟩ ⟨A.K.one_mem,h1,h0⟩ rfl ?_,
    M.good_term _ ⟨1,0,1,0,0,0⟩ ⟨A.K.one_mem,h0,h1⟩ rfl ?_,
    fun s ↦ M.good_term _ ⟨1,1,0,if s then 1 else -1,0,0⟩ ⟨A.K.one_mem,h s,h0⟩ rfl ?_,
    fun s ↦ M.good_term _ ⟨1,0,1,0,if s then 1 else -1,0⟩ ⟨A.K.one_mem,h0,h s⟩ rfl ?_⟩
  all_goals simp [value,coeff,Powers.zero]

/-- The numerator and denominator conditions for perfectoidness of every
one of the eight rational localisations, already in the original ring. -/
theorem good_chart (i : CoverData.Index) :
    Good p (M.data.chart i).den ∧ ∀ t ∈ (M.data.chart i).nums, Good p t := by
  obtain ⟨hp,hq,hx,hy⟩ := M.good_axes
  have hcor : Good p (↑M.correction⁻¹ : A.ring) :=
    ⟨M.correction, IsPowerBounded.of_norm_le_one M.norm_correction.le,
      IsPowerBounded.of_norm_le_one M.norm_correction_inv.le,
      fun _ ↦ 1, (Units.inv_mul M.correction).symm, fun _ ↦ one_pow _⟩
  have hP : Good p M.data.P := hp.mul hcor
  have hQ : Good p M.data.Q := hq.mul hcor
  have hX (s : Bool) : Good p (M.data.X s) := (hx s).mul hcor
  have hY (s : Bool) : Good p (M.data.Y s) := (hy s).mul hcor
  have hw : Good p (M.data.w : A.ring) := M.good_scalar _ M.mem
  have hwi : Good p (↑M.data.w⁻¹ : A.ring) := M.good_scalar _ (A.K.inv_mem M.mem)
  have hw2 : Good p ((M.data.w : A.ring) ^ 2) := by rw [sq]; exact hw.mul hw
  rcases i with s|t|⟨s,t⟩
  · refine ⟨hP, fun a ha ↦ ?_⟩
    rcases (M.data.nums_innerP s a).mp ha with rfl|rfl|rfl
    · exact hw2
    · rw [sq]; exact (hP.mul hP).mul hwi
    exact hX _
  · refine ⟨hQ,fun a ha ↦ ?_⟩
    rcases (M.data.nums_innerQ t a).mp ha with rfl|rfl|rfl
    · exact hw2
    · rw [sq]; exact (hQ.mul hQ).mul hwi
    exact hY _
  · refine ⟨hP.mul hQ,fun a ha ↦ ?_⟩
    rcases (M.data.nums_outer s t a).mp ha with rfl|rfl|rfl|rfl
    · exact hw.mul hP
    · exact hw.mul hQ
    · exact (hX _).mul hQ
    exact hP.mul (hY _)

end LocalPerfectoid.Sparse.Coords.MixedModel
