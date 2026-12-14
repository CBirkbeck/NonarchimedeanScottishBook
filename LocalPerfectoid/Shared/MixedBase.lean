module

public import LocalPerfectoid.Shared.MixedFrobenius

/-!
# The positive coefficient disc and both mixed comparison rings

Take the closed span of the nonnegative grid powers of P. The corrected
positive powers of Q lie in this same closed subring. Every integral finite
polynomial in P has bounded coefficients by the first Gauss norm, so its
root modulo p can be taken term by term. Extending this approximation to
the closure and applying the block argument proves perfectoidness of both
comparison rings before rational localisation.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid AddMonoidAlgebra Filter Topology

variable {p : ℕ} [Fact p.Prime] {K L F : Type} [NontriviallyNormedField K]
  [NontriviallyNormedField L] [NontriviallyNormedField F]

/-- Finite polynomials in the nonnegative grid. -/
def discPoly (K : Type) [NontriviallyNormedField K] (p : ℕ) :
    Subring (AddMonoidAlgebra K ℚ) where
  carrier := { f | ∀ i, f.coeff i ≠ 0 → InGrid p i ∧ 0 ≤ i }
  zero_mem' := by simp
  one_mem' := by
    intro i hi
    change (single (0:ℚ) (1:K)).coeff i ≠ 0 at hi
    rw [coeff_single,Finsupp.single_apply] at hi
    split at hi
    · subst i
      exact ⟨by simpa using InGrid.of_nat p 0,le_rfl⟩
    · contradiction
  neg_mem' := by
    intro f hf i hi
    rw [coeff_neg,Finsupp.neg_apply,neg_ne_zero] at hi
    exact hf i hi
  add_mem' := by
    intro f g hf hg i hi
    by_cases h : f.coeff i = 0
    · rw [coeff_add,Finsupp.add_apply,h,zero_add] at hi
      exact hg i hi
    · exact hf i h
  mul_mem' := by
    intro f g hf hg i hi
    by_contra hh
    apply hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    have h1 := hf j (Finsupp.mem_support_iff.mp hj)
    have h2 := hg k (Finsupp.mem_support_iff.mp hk)
    have hne : j+k ≠ i := fun e => hh (e ▸ ⟨h1.1.add h2.1,add_nonneg h1.2 h2.2⟩)
    exact ite_eq_right hne

namespace GaussMap

variable (e : GaussMap K ℚ F)

def finiteDisc (p : ℕ) : Subring F := (discPoly K p).map e.emb

def disc (p : ℕ) : Subring F := (e.finiteDisc p).topologicalClosure

omit [Fact p.Prime] in
theorem single_mem_disc {i : ℚ} (hi : InGrid p i) (hn : 0 ≤ i) (c : K) :
    e.C c * e.X i ∈ e.disc p := by
  rw [← e.single_formula]
  apply (e.finiteDisc p).le_topologicalClosure
  refine Subring.mem_map.mpr ⟨single i c,?_,rfl⟩
  intro j hj
  rw [coeff_single,Finsupp.single_apply] at hj
  split at hj
  · subst j
    exact ⟨hi,hn⟩
  · contradiction

omit [Fact p.Prime] in
theorem X_mem_disc {i : ℚ} (hi : InGrid p i) (hn : 0 ≤ i) :
    e.X i ∈ e.disc p := by simpa using e.single_mem_disc hi hn 1

theorem C_mem_disc (p : ℕ) (c : K) : e.C c ∈ e.disc p := by
  have h : InGrid p 0 := by simpa using InGrid.of_nat p 0
  simpa using e.single_mem_disc h le_rfl c

variable (g : GaussMap K ℚ L) (h : GaussMap L (ℚ × ℚ × ℚ) F)
    (π : Powers K p) (q : Powers L p)

theorem coefficient_disc (hq : g.Corrected π q) :
    (g.coords h q).CoefficientDisc ((g.extend h).disc p) := by
  let E := g.extend h
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨a,rfl⟩ := RingHom.mem_fieldRange.mp hc
    exact E.C_mem_disc p a
  · intro i hi hn
    exact E.X_mem_disc hi hn
  · intro i hi hn
    obtain ⟨k,n,hk⟩ := hi.degree hn
    have hp : 0 < (p:ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hi' : i = (n:ℚ)/(p:ℚ)^k := by
      rw [eq_div_iff (pow_pos hp _).ne', ← Nat.cast_pow]
      exact hk
    change h.C (q.val i) ∈ E.disc p
    rw [hi',q.val_div_pow,map_pow]
    apply (E.disc p).pow_mem
    have hC : Isometry h.C := .of_dist_eq fun a b => by
      rw [dist_eq_norm,← map_sub,h.norm_C,dist_eq_norm]
    apply (E.finiteDisc p).isClosed_topologicalClosure.mem_of_tendsto
      ((hC.continuous.tendsto _).comp (hq k))
    refine Eventually.of_forall fun m => ?_
    change h.C ((g.C (π.val ((p:ℚ) ^ (k+m))⁻¹) - g.X ((p:ℚ) ^ (k+m))⁻¹) ^ (p^m)) ∈ E.disc p
    rw [map_pow,map_sub]
    exact (E.disc p).pow_mem ((E.disc p).sub_mem (E.C_mem_disc p _)
      (E.X_mem_disc (InGrid.inv_pow p _) (inv_pos.mpr (pow_pos hp _)).le)) _

theorem root_approx_disc [CharZero F] [IsUltrametricDist F] (M : (g.coords h q).MixedModel)
    (outer : Bool) (x : F) (hx : x ∈ (g.extend h).disc p) (hn : ‖x‖ ≤ 1) :
    RootApprox p ((g.coords h q).extended outer) x := by
  let E := g.extend h
  let A := g.coords h q
  refine RootApprox.of_closure M.small_prime (Fact.out : p.Prime).ne_zero ?_ hx hn
  intro z hz hzn
  obtain ⟨f,hf,rfl⟩ := Subring.mem_map.mp hz
  have he : (∑ i ∈ f.coeff.support, E.emb (single i (f.coeff i))) = E.emb f := by
    rw [← map_sum]
    exact congrArg E.emb f.sum_coeff_single
  change RootApprox p (A.extended outer) (E.emb f)
  rw [← he]
  apply Finset.sum_induction _ _ (fun _ _ => RootApprox.add) RootApprox.zero
  intro i hi
  obtain ⟨hg,hpos⟩ := hf i (Finsupp.mem_support_iff.mp hi)
  let t : Term F := ⟨E.C (f.coeff i),i,0,0,0,0⟩
  have h0 : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have ht : A.allowed t := ⟨RingHom.mem_fieldRange.mpr ⟨f.coeff i,rfl⟩,
    Mem.cone hg h0 (neg_nonpos.mpr hpos) hpos, Mem.cone h0 h0 (neg_nonpos.mpr le_rfl) le_rfl⟩
  have ht' : A.good outer t :=
    ⟨A.allowed_grid (Fact.out : p.Prime).two_le ht,Or.inl rfl,fun _ => ht⟩
  obtain ⟨y,hy,hye⟩ := Coords.root_term_mixed M outer t ht'
  have he' : A.value t = E.emb (single i (f.coeff i)) := by
    rw [E.single_formula]
    simp only [Coords.value,Coords.coeff,t,Powers.zero,mul_one]
    rfl
  have hv : ‖y‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (Fact.out : p.Prime).ne_zero zero_le_one
    rw [← norm_pow, hye, M.norms.norm_value t ht'.1, one_pow]
    change ‖E.C (f.coeff i)‖ ≤ _
    rw [E.norm_C]
    exact (E.coeff_le _ _).trans hzn
  rw [← he', ← hye]
  exact RootApprox.exact_pow hy hv

end GaussMap

/-- Both comparison algebras of the constructed example are perfectoid Tate
rings. The base field embeds isometrically into the constant field. -/
theorem exists_mixed_perfectoid_comparisons (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    (hp : ‖(p : K)‖ < 1) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F) (_ : CharZero F) (A : Coords F p) (M : A.MixedModel)
      (σ : K →+* F), Isometry σ ∧ (∀ x, σ x ∈ A.K) ∧ ∀ outer : Bool,
      letI := M.tate_comparison outer
      letI := Coords.MixedModel.complete_comparison (A := A) outer
      IsPerfectoidTateRing p (Coords.MixedModel.comparisonRing A outer) := by
  obtain ⟨L, nL, uL, cL, ⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  obtain ⟨F, nF, uF, cF, ⟨h⟩⟩ := GaussMap.exists_complete L (ℚ × ℚ × ℚ)
  have : CharZero F := charZero_of_injective_ringHom (h.C.comp g.C).injective
  obtain ⟨π,q,hq,⟨M⟩⟩ := g.mixed_model_corrected h hp
  refine ⟨F,nF,uF,cF,this,g.coords h q,M,h.C.comp g.C,?_,?_,?_⟩
  · exact Isometry.of_dist_eq fun x y => by
      rw [dist_eq_norm,← map_sub,RingHom.comp_apply,h.norm_C,g.norm_C,dist_eq_norm]
  · exact fun x => RingHom.mem_fieldRange.mpr ⟨x,rfl⟩
  · intro outer
    exact M.comparison_perfectoid_of_disc outer (g.coefficient_disc h π q hq)
      (g.root_approx_disc h q M outer)

end LocalPerfectoid.Sparse
end
