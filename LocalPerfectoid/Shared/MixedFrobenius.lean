module

public import LocalPerfectoid.Shared.MixedOuter

/-!
# Frobenius on the mixed-characteristic comparison algebras

Uniform approximation by integral p-th powers passes from the positive
coefficient ring to arbitrary blocks by shifting their two lower exponents.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  {p : ℕ} [Fact p.Prime] {S : Subring F}

/-- The approximation condition is expressed in the ambient field norm. -/
def RootApprox (p : ℕ) (S : Subring F) (x : F) : Prop :=
  ∃ y ∈ S, ‖y‖ ≤ 1 ∧ ‖x - y^p‖ ≤ ‖(p:F)‖

namespace RootApprox
variable {x y : F}

omit [IsUltrametricDist F] in
theorem zero : RootApprox p S 0 :=
  ⟨0,S.zero_mem,by simp,by simp [(Fact.out : p.Prime).ne_zero]⟩

theorem sub (hx : RootApprox p S x) (hy : RootApprox p S y) : RootApprox p S (x-y) := by
  obtain ⟨a,ha,han,he⟩ := hx
  obtain ⟨b,hb,hbn,hf⟩ := hy
  refine ⟨a-b,S.sub_mem ha hb,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le han (by rwa [norm_neg]))
  have h : ‖(a-b)^p - (a^p-b^p)‖ ≤ ‖(p:F)‖ := by
    simpa only [pow_zero, Nat.zero_add, pow_one] using
      Mixed.binomial_estimate (Fact.out : p.Prime) han hbn 0
  rw [show x-y-(a-b)^p = (x-a^p) + (-(y-b^p) + -((a-b)^p - (a^p-b^p))) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le he <|
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) (by rwa [norm_neg]))

theorem add (hx : RootApprox p S x) (hy : RootApprox p S y) : RootApprox p S (x+y) := by
  simpa using hx.sub (zero.sub hy)

omit [Fact p.Prime] [IsUltrametricDist F] in
theorem exact_pow {a : F} (ha : a ∈ S) (han : ‖a‖ ≤ 1) : RootApprox p S (a^p) :=
  ⟨a,ha,han,by simp⟩

omit [Fact p.Prime] [IsUltrametricDist F] in
theorem scale (hx : RootApprox p S x) {a : F} (ha : a ∈ S) (han : ‖a‖ ≤ 1) :
    RootApprox p S (x * a^p) := by
  obtain ⟨b,hb,hbn,he⟩ := hx
  refine ⟨b*a,S.mul_mem hb ha,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) han).trans hbn
  · rw [mul_pow, ← sub_mul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) han)).trans he

omit [Fact p.Prime] in
theorem nearby (hx : RootApprox p S x) (hy : ‖y-x‖ ≤ ‖(p:F)‖) : RootApprox p S y := by
  obtain ⟨a,ha,han,he⟩ := hx
  refine ⟨a,ha,han,?_⟩
  rw [show y-a^p = (y-x)+(x-a^p) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy he)

omit [Fact p.Prime] in
theorem of_closure [CharZero F] {B : Subring F}
    (hp : ‖(p:F)‖ < 1) (hp0 : p ≠ 0)
    (h : ∀ x ∈ B, ‖x‖ ≤ 1 → RootApprox p S x) (hy : y ∈ B.topologicalClosure)
    (hn : ‖y‖ ≤ 1) : RootApprox p S y := by
  change y ∈ closure (B : Set F) at hy
  obtain ⟨x,hx,he⟩ := Metric.mem_closure_iff.mp hy ‖(p:F)‖
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp0))
  rw [dist_eq_norm] at he
  refine (h x hx ?_).nearby he.le
  have hb := IsUltrametricDist.norm_add_le_max y (-(y-x))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at hb
  exact hb.trans (max_le hn (he.trans hp).le)

end RootApprox

namespace Coords
variable {A : Coords F p} (M : A.MixedModel) (outer : Bool)

omit [IsUltrametricDist F] in
include M in
theorem root_term_mixed (t : Term F) (ht : A.good outer t) :
    ∃ y ∈ A.extended outer, y ^ p = A.value t := by
  obtain ⟨hc,hm,hn,hi,hj,hd⟩ := ht.1
  obtain ⟨b,hb,hc'⟩ := M.roots _ hc
  let u : Term F := ⟨b,t.m/p,t.n/p,t.i/p,t.j/p,t.d/p⟩
  have hu : A.good outer u := by
    refine ⟨⟨hb,hm.divide,hn.divide,hi.divide,hj.divide,hd.divide⟩, ?_, ?_⟩
    · exact ht.2.1.imp_left (fun h => by simp [u,h])
    · intro h
      have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have ht0 := (div_eq_zero_iff.mp (show t.d / p = 0 from h)).resolve_right hp
      have ha := (ht.2.2 ht0).2
      rw [ht0] at ha
      exact ⟨hb, by rw [h]; exact ⟨ha.1.divide_zero,ha.2.divide_zero⟩⟩
  refine ⟨A.value u, A.expansion_term outer hu, ?_⟩
  simp only [value, coeff, u, mul_pow, hc', A.P.divide_pow hm, A.Q.divide_pow hn,
    A.X.divide_pow hi, A.Y.divide_pow hj, A.Z.divide_pow hd.inGrid]


/-- The three coefficient properties needed from the P-disc. -/
structure CoefficientDisc (A : Coords F p) (B : Subring F) : Prop where
  scalars : ∀ c ∈ A.K, c ∈ B
  powersP : ∀ i, InGrid p i → 0 ≤ i → A.P.val i ∈ B
  powersQ : ∀ i, InGrid p i → 0 ≤ i → A.Q.val i ∈ B

omit [IsUltrametricDist F] in
private theorem base_shift (i j d : ℚ) (l : List (Term F))
    (hl : ∀ t ∈ l, A.good outer t ∧ t.i = i ∧ t.j = j ∧ t.d = d)
    (hne : l ≠ []) :
    ∃ m n : ℚ, A.good outer ⟨1,m,n,i,j,d⟩ ∧ ∀ t ∈ l, m ≤ t.m ∧ n ≤ t.n := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hg, rfl,rfl,rfl⟩ := hl t ht
  obtain ⟨_,_,_,hi,hj,hd⟩ := hg.1
  by_cases he : t.d = 0
  · have hgabs {i : ℚ} (h : InGrid p i) : InGrid p |i| := by
      rcases le_total 0 i with h0|h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0]; exact h.neg
    refine ⟨|t.i|,|t.j|,⟨⟨A.K.one_mem,hgabs hi,hgabs hj,hi,hj,hd⟩,hg.2.1,?_⟩,?_⟩
    · intro h
      refine ⟨A.K.one_mem,?_,?_⟩
      · rw [h]; exact Mem.cone (hgabs hi) hi (neg_abs_le _) (le_abs_self _)
      · rw [h]; exact Mem.cone (hgabs hj) hj (neg_abs_le _) (le_abs_self _)
    · intro u hu
      obtain ⟨ha,hi',hj',hd'⟩ := hl u hu
      have hh := (ha.2.2 (hd'.trans he)).2
      rw [hi', hj', hd', he] at hh
      obtain ⟨_,_,h1,h2⟩ := (Mem.zero_iff (Fact.out : p.Prime).two_le).mp hh.1
      obtain ⟨_,_,h3,h4⟩ := (Mem.zero_iff (Fact.out : p.Prime).two_le).mp hh.2
      exact ⟨abs_le.mpr ⟨h1,h2⟩,abs_le.mpr ⟨h3,h4⟩⟩
  · obtain ⟨m,hm,hml⟩ := lower_bound_grid p l Term.m
    obtain ⟨n,hn,hnl⟩ := lower_bound_grid p l Term.n
    exact ⟨m,n,⟨⟨A.K.one_mem,hm,hn,hi,hj,hd⟩,hg.2.1,fun h => False.elim (he h)⟩,
      fun u hu => ⟨hml u hu,hnl u hu⟩⟩

omit [IsUltrametricDist F] [Fact p.Prime] in
private theorem factor_block {B : Subring F} (hb : A.CoefficientDisc B)
    (s : Term F) (hs : A.grid s) (l : List (Term F))
    (hl : ∀ t ∈ l, A.grid t ∧ t.i = s.i ∧ t.j = s.j ∧ t.d = s.d ∧ s.m ≤ t.m ∧ s.n ≤ t.n)
    (hc : s.c = 1) : ∃ b ∈ B, (l.map A.value).sum = b * A.value s := by
  induction l with
  | nil => exact ⟨0,B.zero_mem,by simp⟩
  | cons t ts ih =>
    obtain ⟨b,hb',he⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    obtain ⟨⟨hc',hm,hn,-⟩,hi,hj,hd,hml,hnl⟩ := hl t (by simp)
    let a := t.c * A.P.val (t.m-s.m) * A.Q.val (t.n-s.n)
    have hm' := hm.sub hs.2.1
    have hn' := hn.sub hs.2.2.1
    have ha : a ∈ B := B.mul_mem (B.mul_mem (hb.scalars _ hc')
      (hb.powersP _ hm' (sub_nonneg.mpr hml))) (hb.powersQ _ hn' (sub_nonneg.mpr hnl))
    refine ⟨a+b,B.add_mem ha hb',?_⟩
    rw [List.map_cons, List.sum_cons, he, add_mul]
    have hp := A.P.add hm' hs.2.1
    have hq := A.Q.add hn' hs.2.2.1
    rw [sub_add_cancel] at hp hq
    simp only [value,coeff,a,hc,one_mul,hi,hj,hd,hp,hq]
    ac_rfl

include M in
theorem root_approx_extended {B : Subring F} (hb : A.CoefficientDisc B)
    (hbase : ∀ x ∈ B, ‖x‖ ≤ 1 → RootApprox p (A.extended outer) x)
    (x : F) (hx : x ∈ A.extended outer) (hn : ‖x‖ ≤ 1) :
    RootApprox p (A.extended outer) x := by
  obtain ⟨l,hl,rfl⟩ := (show A.expansion outer x from hx)
  apply A.of_blocks (RootApprox p (A.extended outer)) RootApprox.zero
    (fun _ _ => RootApprox.add) l
  intro i j d
  let L := block i j d l
  by_cases he : L = []
  · change RootApprox p _ (L.map A.value).sum
    rw [he,List.map_nil,List.sum_nil]
    exact RootApprox.zero
  have hall : ∀ u ∈ L, A.good outer u ∧ u.i = i ∧ u.j = j ∧ u.d = d := by
    intro u hu
    obtain ⟨h,hw⟩ := List.mem_filter.mp hu
    exact ⟨hl u h, of_decide_eq_true hw⟩
  obtain ⟨m,n,hs,hlo⟩ := base_shift outer i j d L hall he
  let s : Term F := ⟨1,m,n,i,j,d⟩
  obtain ⟨b,hb',hbe⟩ := factor_block hb s hs.1 L
    (fun u hu => ⟨(hall u hu).1.1,(hall u hu).2.1,(hall u hu).2.2.1,
      (hall u hu).2.2.2,hlo u hu⟩) rfl
  have hbn := (A.norm_block_mixed M l (fun u hu => (hl u hu).1) i j d).trans hn
  have hsn : ‖A.value s‖ = 1 := (M.norms.norm_value s hs.1).trans norm_one
  change ‖(L.map A.value).sum‖ ≤ 1 at hbn
  rw [hbe, norm_mul, hsn, mul_one] at hbn
  obtain ⟨z,hz,hze⟩ := root_term_mixed M outer s hs
  have hzn : ‖z‖ ≤ 1 := le_of_pow_le_pow_left₀ (Fact.out : p.Prime).ne_zero zero_le_one
    (by rw [← norm_pow,hze,hsn,one_pow])
  change RootApprox p _ (L.map A.value).sum
  rw [hbe,← hze]
  exact (hbase b hb' hbn).scale hz hzn

namespace MixedModel

theorem scalar_mem {c : F} (hc : c ∈ A.K) : c ∈ comparisonRing A outer :=
  (A.extended outer).le_topologicalClosure (A.expansion_scalar outer hc)

include M in
theorem tate_comparison : IsTateRing (comparisonRing A outer) := by
  exact (comparisonRing A outer).isTateRing_of_isPseudoUniformizer (Units.mk0 M.w M.ne)
    (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨M.ne,M.small⟩)
    (scalar_mem outer M.mem) (scalar_mem outer (A.K.inv_mem M.mem))

theorem complete_comparison [CompleteSpace F] : CompleteSpace (comparisonRing A outer) :=
  (A.extended outer).isClosed_topologicalClosure.completeSpace_coe

include M in
theorem comparison_perfectoid_of_disc [CompleteSpace F] [CharZero F]
    {B : Subring F} (hb : A.CoefficientDisc B)
    (hbase : ∀ x ∈ B, ‖x‖ ≤ 1 → RootApprox p (A.extended outer) x) :
    letI := M.tate_comparison outer
    letI := complete_comparison (A := A) outer
    IsPerfectoidTateRing p (comparisonRing A outer) := by
  let _ := M.tate_comparison outer
  let _ := complete_comparison (A := A) outer
  let S := comparisonRing A outer
  have hp0 : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨π,hπ,hπp⟩ := M.roots (p:F) (natCast_mem A.K p)
  have hπ0 : π ≠ 0 := fun h => hp0 <| by
    rw [← hπp,h,zero_pow (Fact.out : p.Prime).ne_zero]
  have hπn : ‖π‖ < 1 :=
    lt_of_pow_lt_pow_left₀ p zero_le_one (by rw [← norm_pow,hπp,one_pow]; exact M.small_prime)
  let u : S := ⟨π,scalar_mem outer hπ⟩
  have hu : IsUnit u := IsUnit.of_mul_eq_one (⟨π⁻¹,scalar_mem outer
    (A.K.inv_mem hπ)⟩ : S) (Subtype.ext (mul_inv_cancel₀ hπ0))
  have hpu : IsPseudoUniformizer u := .of_norm_lt_one hu hπn
  have hpow : IsPowMul (‖·‖ : S → ℝ) := fun x _ _ => norm_pow x _
  have : IsUniform S := IsUniform.of_isPowMul hpu hpow
  let C := powerBoundedSubring S
  let e : C →+* F := S.subtype.comp C.subtype
  let t : C := ⟨u,mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hπn.le)⟩
  apply isPerfectoidTateRing_iff_frobenius_surjective_modP.mpr
  refine ⟨t,hpu,dvd_of_eq ?_,?_⟩
  · apply S.subtype_injective.comp C.subtype_injective
    change e (t ^ p) = e (p:C)
    rw [map_pow,map_natCast]
    exact hπp
  intro x
  have hx : ‖e x‖ ≤ 1 :=
    (hpu.isPowerBounded_iff_norm_le_one hpow).mp (mem_powerBoundedSubring.mp x.property)
  obtain ⟨y,hy,hyn,he⟩ := RootApprox.of_closure M.small_prime (Fact.out : p.Prime).ne_zero
    (root_approx_extended M outer hb hbase) (y := e x) x.val.property hx
  let y' : S := ⟨y,(A.extended outer).le_topologicalClosure hy⟩
  let z : C := ⟨y',mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hyn)⟩
  let d := (e x - y^p) / (p:F)
  have hd : d ∈ S := by
    unfold d
    rw [div_eq_mul_inv]
    exact S.mul_mem (S.sub_mem x.val.property (S.pow_mem y'.property p))
      (scalar_mem outer (A.K.inv_mem (natCast_mem A.K p)))
  have hdn : ‖d‖ ≤ 1 := by
    unfold d
    rw [norm_div]
    exact div_le_one_of_le₀ he (norm_nonneg _)
  let D : C := ⟨⟨d,hd⟩,mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hdn)⟩
  refine ⟨z,D,?_⟩
  apply S.subtype_injective.comp C.subtype_injective
  change e (x - z^p) = e ((p:C)*D)
  rw [map_sub,map_pow,map_mul,map_natCast]
  exact (mul_div_cancel₀ _ hp0).symm

end MixedModel
end Coords
end LocalPerfectoid.Sparse
end
