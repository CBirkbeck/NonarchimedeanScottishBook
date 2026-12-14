module

public import LocalPerfectoid.Shared.TameField
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# A Frobenius spanning set for the completed tame field

The Frobenius image of a closed subfield of a perfect normed field is closed.
Adjoining the parameter gives a finite extension, still closed. Every prime-to-p
root of the parameter lies in this extension by Bézout's identity.
-/

open IntermediateField

namespace ScottishBookTame

noncomputable section

variable {K : Type*} [NormedField K] [IsAlgClosed K] [CompleteSpace K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [CompleteSpace K] in
private theorem closed_frob_image (E : Subfield K) (hc : IsClosed (E : Set K)) :
    IsClosed (E.map (frobenius K p) : Set K) := by
  have hroot : Continuous (frobeniusEquiv K p).symm := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε ^ p, pow_pos hε _, fun b hb => ?_⟩
    apply lt_of_pow_lt_pow_left₀ p hε.le
    rw [dist_eq_norm, ← norm_pow, sub_pow_char, frobeniusEquiv_symm_pow_p,
      frobeniusEquiv_symm_pow_p, ← dist_eq_norm]
    exact hb
  have heq : (E.map (frobenius K p) : Set K) = (frobeniusEquiv K p).symm ⁻¹' (E : Set K) := by
    ext x
    change x ∈ E.map (frobenius K p) ↔ (frobeniusEquiv K p).symm x ∈ E
    rw [Subfield.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (frobeniusEquiv_symm_apply_frobenius K p y).symm ▸ hy
    · intro hx
      exact ⟨_, hx, frobenius_apply_frobeniusEquiv_symm K p x⟩
  rw [heq]
  exact hc.preimage hroot

omit [CompleteSpace K] [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem mem_of_coprime_powers (S : Subfield K) {x : K} {e : ℕ}
    (hp : e.Coprime p) (he : x ^ e ∈ S) (hx : x ^ p ∈ S) : x ∈ S := by
  by_cases hz : x = 0
  · exact hz.symm ▸ S.zero_mem
  have h := Nat.gcd_eq_gcd_ab e p
  rw [hp.gcd_eq_one, Nat.cast_one] at h
  have h' : x = (x ^ e) ^ e.gcdA p * (x ^ p) ^ e.gcdB p := by
    calc
      x = x ^ (1 : ℤ) := (zpow_one x).symm
      _ = _ := by rw [h, zpow_add₀ hz, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact h'.symm ▸ S.mul_mem (S.zpow_mem he _) (S.zpow_mem hx _)

omit [CompleteSpace K] [IsAlgClosed K] [CharP K p] in
private theorem adjoin_short_expansion (F : Subfield K) (t : K) (ht : t ^ p ∈ F)
    (a : K) (ha : a ∈ adjoin F ({t} : Set K)) :
    ∃ b : Fin p → F, ∑ i, (b i : K) * t ^ i.val = a := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hi : IsIntegral F t :=
    IsIntegral.of_pow hp (isIntegral_algebraMap (A := K) (x := (⟨_, ht⟩ : F)))
  let v := fun i : Fin p => t ^ i.val
  have hspan : a ∈ Submodule.span F (Set.range v) := by
    change a ∈ (adjoin F ({t} : Set K)).toSubalgebra.toSubmodule at ha
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure] at ha
    refine Submodule.span_le.mpr (fun y hy => ?_) ha
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    let i : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    have hmem : v i ∈ Submodule.span F (Set.range v) :=
      Submodule.subset_span (Set.mem_range_self i)
    let c : F := ⟨(t ^ p) ^ (n / p), F.pow_mem ht _⟩
    have hmul := (Submodule.span F (Set.range v)).smul_mem c hmem
    change (t ^ p) ^ (n / p) * t ^ (n % p) ∈ Submodule.span F (Set.range v) at hmul
    rw [mul_comm, ← pow_mul, ← pow_add, Nat.mod_add_div] at hmul
    exact hmul
  exact (Submodule.mem_span_range_iff_exists_fun F).mp hspan

/-- The completed tame field is generated over its Frobenius image by `t`. -/
theorem tame_basis (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (a : tame p t) :
    ∃ c : Fin p → tame p t, a = ∑ i, c i ^ p * (⟨t, mem_tame p t⟩ : tame p t) ^ i.val := by
  let E := tame p t
  let F := E.map (frobenius K p)
  let L := adjoin F ({t} : Set K)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have htp : t ^ p ∈ F := Subfield.mem_map.mpr ⟨t, mem_tame p t, rfl⟩
  have hclosed : IsClosed (L.toSubfield : Set K) := by
    let : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne (by
      refine ⟨⟨_, htp⟩, ?_, ?_⟩
      · exact fun h => pow_ne_zero p (norm_pos_iff.mp ht) (congrArg Subtype.val h)
      · change ‖t ^ p‖ ≠ 1
        rw [norm_pow]
        exact (pow_lt_one₀ ht.le ht' hp.ne').ne)
    let : CompleteSpace F := (closed_frob_image p E (tame_closed p t)).completeSpace_coe
    have hi : IsIntegral F t :=
      IsIntegral.of_pow hp (isIntegral_algebraMap (A := K) (x := (⟨_, htp⟩ : F)))
    let : FiniteDimensional F L.toSubalgebra.toSubmodule := adjoin.finiteDimensional hi
    exact L.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have hFL : F ≤ L.toSubfield := fun x hx => L.algebraMap_mem (⟨x, hx⟩ : F)
  have hEL : E ≤ L.toSubfield := by
    apply (tameRat p t).topologicalClosure_minimal _ hclosed
    apply Subfield.closure_le.mpr
    rintro x (hx | ⟨e, he, hcp, hx⟩)
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x hp
      have hz' : z ∈ constants p K := by
        let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
        change IsIntegral (ZMod p) z
        apply IsIntegral.of_pow hp
        rw [hz]
        exact hx
      have hzE : z ∈ E := (tameRat p t).le_topologicalClosure
        (Subfield.subset_closure (show z ∈ {y : K | y ∈ constants p K ∨
         ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ y ^ e = t} from Or.inl hz'))
      exact hFL (Subfield.mem_map.mpr ⟨z, hzE, hz⟩)
    · have hxE : x ∈ E := (tameRat p t).le_topologicalClosure
        (Subfield.subset_closure (show x ∈ {y : K | y ∈ constants p K ∨
         ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ y ^ e = t} from Or.inr ⟨e, he, hcp, hx⟩))
      apply mem_of_coprime_powers p _ hcp
      · rw [hx]
        exact mem_adjoin_simple_self _ _
      · exact hFL (Subfield.mem_map.mpr ⟨x, hxE, rfl⟩)
  obtain ⟨b, hb⟩ := adjoin_short_expansion p F t htp a (hEL a.property)
  have hcoeff (i : Fin p) : ∃ u : E, (u : K) ^ p = (b i : K) := by
    obtain ⟨u, hu, hu'⟩ := Subfield.mem_map.mp (b i).property
    exact ⟨⟨u, hu⟩, hu'⟩
  choose c hc using hcoeff
  refine ⟨c, E.subtype.injective ?_⟩
  rw [map_sum]
  simpa only [map_mul, map_pow, Subfield.subtype_apply, hc] using hb.symm

end

end ScottishBookTame
