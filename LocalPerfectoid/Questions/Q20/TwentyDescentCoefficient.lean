module

public import LocalPerfectoid.Questions.Q20.TwentyDescentSwan
public import LocalPerfectoid.Questions.Q03.InvariantRoots
import Mathlib.Tactic.Ring

/-!
# Recovering a scalar on a collision fibre

The coefficient of the first possible power of U in
∏ (zᵢ + U(X + yᵢ)) is c (X + Y)^r, where r counts the vanishing zᵢ
and Y is the common value of the corresponding yᵢ. The coefficient
at a prescribed lower index is zero. This permits specialization to
primes where the number of vanishing factors increases.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open Polynomial

variable {ι R K : Type} [Fintype ι] [CommRing R] [CommRing K]

def denominator (z : ι → R) : R[X] := ∏ i, (C (z i) + X)

def deformation (z y : ι → R) : R[X][X] :=
  ∏ i, (C (C (z i)) + X * C (X + C (y i)))

theorem denominator_map (z : ι → R) (f : R →+* K) :
    (denominator z).map f = denominator (f ∘ z) := by
  simp [denominator, Polynomial.map_prod]

theorem deformation_map (z y : ι → R) (f : R →+* K) :
    (deformation z y).map (mapRingHom f) = deformation (f ∘ z) (f ∘ y) := by
  simp [deformation, Polynomial.map_prod]

variable [IsDomain K]

theorem coefficient_identity (z y : ι → K) (Y : K) (hy : ∀ i, z i = 0 → y i = Y)
    (r : ℕ) (hr : ∀ m < r, (denominator z).coeff m = 0) :
    (deformation z y).coeff r = C ((denominator z).coeff r) * (X + C Y) ^ r := by
  classical
  let S := Finset.univ.filter (fun i ↦ z i = 0)
  let T := Finset.univ.filter (fun i ↦ ¬z i = 0)
  let F : K[X] := ∏ i ∈ T, (C (z i) + X)
  let H : K[X][X] := ∏ i ∈ T, (C (C (z i)) + X * C (X + C (y i)))
  have hd : denominator z = X ^ S.card * F := by
    unfold denominator
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ z i = 0)]
    congr 1
    change (∏ i ∈ S, (C (z i) + X)) = _
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hh : deformation z y = X ^ S.card * (C ((X + C Y) ^ S.card) * H) := by
    unfold deformation
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ z i = 0),
      ← mul_assoc, map_pow, ← mul_pow]
    congr 1
    change (∏ i ∈ S, (C (C (z i)) + X * C (X + C (y i)))) = _
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have h := (Finset.mem_filter.mp hi).2
      simp [h, hy i h]
  have hf : F.coeff 0 = ∏ i ∈ T, z i := by
    simp [F, coeff_zero_prod]
  have h0 : F.coeff 0 ≠ 0 := by
    rw [hf]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hh0 : H.coeff 0 = C (F.coeff 0) := by
    rw [hf, map_prod]
    simp [H, coeff_zero_prod]
  have hle : r ≤ S.card := by
    by_contra! h
    have hbad := hr S.card h
    rw [hd, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hbad
    exact h0 hbad
  rw [hh, hd, coeff_X_pow_mul', coeff_X_pow_mul']
  obtain h | h := hle.eq_or_lt
  · rw [h, ite_eq_left le_rfl, ite_eq_left le_rfl, Nat.sub_self, coeff_C_mul, hh0, mul_comm]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h), map_zero, zero_mul]

theorem recover_coefficient (z y : ι → K) (Y : K) (hy : ∀ i, z i = 0 → y i = Y)
    (r : ℕ) (hr : ∀ m < r, (denominator z).coeff m = 0) (j : ℕ) (hj : j ≤ r) :
    ((deformation z y).coeff r).coeff (r - j) =
      ((denominator z).coeff r * (r.choose j : K)) * Y ^ j := by
  rw [coefficient_identity z y Y hy r hr, coeff_C_mul, coeff_X_add_C_pow,
    Nat.sub_sub_self hj, Nat.choose_symm hj, mul_comm (Y ^ j), mul_assoc]

end ScottishTwenty.Descent

namespace ScottishTwenty.Descent
open Polynomial LocalPerfectoid.ScottishBook.InvariantRoots

variable {B R ι : Type} [CommRing B] [CommRing R] [Algebra B R]

private theorem residue_root {q : Ideal B} [q.IsPrime] [PerfectField q.ResidueField]
    (p : ℕ) [Fact p.Prime] [CharP q.ResidueField p] (s a : B) (hs : s ∉ q) :
    ∃ t b : B, t ∉ q ∧ t ^ p * a - b ^ p * s ∈ q := by
  let f := algebraMap B q.ResidueField
  have := PerfectField.toPerfectRing (K := q.ResidueField) p
  obtain ⟨z, hz⟩ := surjective_frobenius q.ResidueField p (f a / f s)
  obtain ⟨b, t, ht, hbt⟩ := IsFractionRing.div_surjective (B ⧸ q) z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  have ht' : t ∉ q := fun h ↦ nonZeroDivisors.ne_zero ht (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have ht0 : f t ≠ 0 := Ideal.algebraMap_residueField_eq_zero.not.mpr ht'
  have hs0 : f s ≠ 0 := Ideal.algebraMap_residueField_eq_zero.not.mpr hs
  change f b / f t = z at hbt
  refine ⟨t, b, ht', Ideal.algebraMap_residueField_eq_zero.mp ?_⟩
  change f _ = 0
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, mul_comm (f t ^ p)]
  rw [← hbt, frobenius_def, div_pow] at hz
  exact ((div_eq_div_iff (pow_ne_zero _ ht0) hs0).mp hz).symm

theorem ScalarFibre.of_pow {q : Ideal B} [hq : q.IsPrime] [PerfectField q.ResidueField]
    (p : ℕ) [hp : Fact p.Prime] [CharP q.ResidueField p] {Y : R}
    (h : ScalarFibre q (Y ^ p)) : ScalarFibre q Y := by
  obtain ⟨s, a, hs, ha⟩ := h
  obtain ⟨t, b, ht, hb⟩ := residue_root p s a hs
  refine ⟨s * t, s * b, fun e ↦ (hq.mem_or_mem e).elim hs ht, ?_⟩
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro Q ⟨hQ, hQp⟩
  let i := algebraMap B R
  let g := Ideal.Quotient.mk Q
  let f := g.comp i
  have hkill {d : B} (hd : d ∈ q) : f d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.mem_map_of_mem _ hd))
  have : CharP (R ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [← map_natCast f]
    apply hkill
    exact Ideal.algebraMap_residueField_eq_zero.mp (by rw [map_natCast, CharP.cast_eq_zero])
  have h1 : f s * g Y ^ p = f a := by
    have e := Ideal.Quotient.eq.mpr (hQp.isRadical (Ideal.radical_mono hQ ha))
    rw [map_mul, map_pow] at e
    exact e
  have h2 := hkill hb
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero] at h2
  apply Ideal.Quotient.eq.mp
  rw [map_mul]
  change f (s * t) * g Y = f (s * b)
  rw [map_mul, map_mul, mul_assoc]
  by_cases he : f s = 0
  · rw [he, zero_mul, zero_mul]
  congr 1
  apply frobenius_inj (R ⧸ Q) p
  rw [frobenius_def, frobenius_def, mul_pow]
  apply mul_right_cancel₀ he
  rw [mul_assoc, mul_comm (g Y ^ p), h1, h2]

theorem ScalarFibre.of_pow_iter {q : Ideal B} [q.IsPrime] [PerfectField q.ResidueField]
    (p : ℕ) [Fact p.Prime] [CharP q.ResidueField p] {Y : R} (k : ℕ)
    (h : ScalarFibre q (Y ^ (p ^ k))) : ScalarFibre q Y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul] at h
    exact ih (ScalarFibre.of_pow p h)

variable [Fintype ι]

/-- The denominator and the deformation coefficients descend to B. Their
first possible terms determine a scalar on every reduced fibre, even at
roots whose multiplicity is divisible by the residue characteristic. -/
theorem scalar_of_coefficients (z y : ι → R) (Y : R)
    (hcol : ∀ i, Y - y i ∈ (Ideal.span {z i}).radical)
    (d : ℕ → B) (hd : ∀ n, algebraMap B R (d n) = (denominator z).coeff n)
    (hd0 : d 0 = 0) (hd1 : ∃ n, d n = 1)
    (hh : ∀ n j, ((deformation z y).coeff n).coeff j ∈ (algebraMap B R).range)
    (q : Ideal B) [hq : q.IsPrime] [PerfectField q.ResidueField] :
    ScalarFibre q Y := by
  classical
  have hex : ∃ n, d n ∉ q := by
    obtain ⟨n, hn⟩ := hd1
    exact ⟨n, hn ▸ hq.one_notMem⟩
  let r := Nat.find hex
  have hr : d r ∉ q := Nat.find_spec hex
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun e ↦ hr (by rw [e, hd0]; exact q.zero_mem)
  have recover (j : ℕ) (hj : j ≤ r) (hj' : (r.choose j : q.ResidueField) ≠ 0) :
      ScalarFibre q (Y ^ j) := by
    obtain ⟨b, hb⟩ := hh r (r - j)
    have hbin : (r.choose j : B) ∉ q := by
      rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast]
      exact hj'
    refine ⟨d r * (r.choose j : B), b, fun e ↦ (hq.mem_or_mem e).elim hr hbin, ?_⟩
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro Q ⟨hQ, hQp⟩
    let g := Ideal.Quotient.mk Q
    have hy (i : ι) (hi : (g ∘ z) i = 0) : (g ∘ y) i = g Y := by
      have hz : z i ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hi
      exact (Ideal.Quotient.eq.mpr (hQp.isRadical (Ideal.radical_mono
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)) (hcol i)))).symm
    have hmin (m : ℕ) (hm : m < r) : (denominator (g ∘ z)).coeff m = 0 := by
      have hx : d m ∈ q := not_not.mp (Nat.find_min hex hm)
      rw [← denominator_map, coeff_map, ← hd]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.mem_map_of_mem _ hx))
    have h := recover_coefficient _ _ _ hy r hmin j hj
    rw [← deformation_map, ← denominator_map, coeff_map, coeff_map] at h
    change ((deformation z y).coeff r |>.map g).coeff (r - j) = _ at h
    rw [coeff_map] at h
    apply Ideal.Quotient.eq.mp
    rw [map_mul, map_mul, map_mul, hd, hb, map_pow, map_natCast, map_natCast]
    exact h.symm
  rcases CharP.exists' q.ResidueField with hzero | ⟨p, hp, hp'⟩
  · simpa using recover 1 hr0 (by rw [Nat.choose_one_right]; exact_mod_cast hr0.ne')
  · let k := multiplicity p r
    have hj : p ^ k ≤ r := Nat.le_of_dvd hr0 (pow_multiplicity_dvd p r)
    have hbin : (r.choose (p ^ k) : q.ResidueField) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff _ p]
      exact hp.out.coprime_iff_not_dvd.mp (choose_coprime p hr0).symm
    exact ScalarFibre.of_pow_iter p k (recover _ hj hbin)

end ScottishTwenty.Descent

namespace ScottishTwenty.Descent
open Polynomial

variable {B R ι : Type} [CommRing B] [CommRing R] [Algebra B R]
    [Algebra.IsIntegral B R] [IsReduced R] [Fintype ι]

/-- Recover Y in B from coefficients and ordinary collision conditions.
In an ordered splitting algebra take zᵢ = b − xᵢ, where xᵢ run through
all roots, and take Y to agree with yᵢ wherever b = xᵢ. -/
theorem descend_collision (hinj : Function.Injective (algebraMap B R))
    (hs : SwanSeminormal B) (hf : ∀ (q : Ideal B) [q.IsPrime], PerfectField q.ResidueField)
    (z y : ι → R) (Y : R) (hz : ∏ i, z i = 0)
    (hcol : ∀ i, Y - y i ∈ (Ideal.span {z i}).radical)
    (hd : ∀ n, (denominator z).coeff n ∈ (algebraMap B R).range)
    (hh : ∀ n j, ((deformation z y).coeff n).coeff j ∈ (algebraMap B R).range) :
    ∃ b, algebraMap B R b = Y := by
  choose d hd' using fun n ↦ RingHom.mem_range.mp (hd n)
  have hd0 : d 0 = 0 := by
    apply hinj
    rw [hd', map_zero (algebraMap B R)]
    simpa only [denominator, coeff_zero_prod, coeff_add, coeff_C_zero, coeff_X_zero,
      add_zero] using hz
  have hmon : (denominator z).Monic := by
    apply monic_prod_of_monic
    intro i _
    rw [add_comm]
    exact monic_X_add_C _
  have hd1 : ∃ n, d n = 1 :=
    ⟨(denominator z).natDegree, hinj (by rw [hd', map_one, hmon.coeff_natDegree])⟩
  apply integral_descent hinj hs Y
  intro q hq
  have := hf q
  exact scalar_of_coefficients z y Y hcol d hd' hd0 hd1 hh q

end ScottishTwenty.Descent

namespace ScottishTwenty.Descent
open Polynomial

variable {B R P ι G : Type} [CommRing B] [CommRing R] [CommRing P] [Algebra B R]
    [Fintype ι] [Group G] [MulAction G ι] [MulSemiringAction G P]

private theorem eval_fixed_coeff (G : Type) [Group G] [MulSemiringAction G P]
    (s : P →+* R)
    (hs : ∀ a : P, (∀ g : G, g • a = a) → s a ∈ (algebraMap B R).range)
    (b : B) (f : P[X])
    (hf : ∀ g : G, f.map (MulSemiringAction.toRingHom G P g) = f) :
    eval₂RingHom s (algebraMap B R b) f ∈ (algebraMap B R).range := by
  change eval₂ _ _ _ ∈ _
  rw [eval₂_eq_sum, sum_def]
  apply Subring.sum_mem
  intro j _
  apply Subring.mul_mem _ _ (Subring.pow_mem _ (show algebraMap B R b ∈
    (algebraMap B R).range from ⟨b, rfl⟩) _)
  apply hs
  intro g
  exact (coeff_map (p := f) (MulSemiringAction.toRingHom G P g) j).symm.trans
    (congrArg (fun h : P[X] ↦ h.coeff j) (hf g))

/-- Coefficient descent uses only simultaneous equivariance. The action on
the labels need not be transitive or faithful. -/
theorem equivariant_coefficients (s : P →+* R)
    (hs : ∀ a : P, (∀ g : G, g • a = a) → s a ∈ (algebraMap B R).range)
    (b : B) (x y : ι → P)
    (hx : ∀ (g : G) i, g • x i = x (g • i))
    (hy : ∀ (g : G) i, g • y i = y (g • i)) :
    let z := fun i ↦ algebraMap B R b - s (x i)
    (∀ n, (denominator z).coeff n ∈ (algebraMap B R).range) ∧
    (∀ n j, ((deformation z (s ∘ y)).coeff n).coeff j ∈ (algebraMap B R).range) := by
  let u : ι → P[X] := fun i ↦ X - C (x i)
  let v : ι → P[X] := fun i ↦ C (y i)
  let f := eval₂RingHom s (algebraMap B R b)
  let α := fun g ↦ mapRingHom (MulSemiringAction.toRingHom G P g)
  have hu (g : G) : α g ∘ u = u ∘ MulAction.toPerm g := by
    ext1 i
    simp [α, u, hx]
  have hv (g : G) : α g ∘ v = v ∘ MulAction.toPerm g := by
    ext1 i
    simp [α, v, hy]
  have hfu : f ∘ u = fun i ↦ algebraMap B R b - s (x i) := by
    ext1 i
    change eval₂ _ _ (X - C (x i)) = _
    rw [eval₂_sub, eval₂_X, eval₂_C]
  have hfv : f ∘ v = s ∘ y := by
    ext1 i
    exact eval₂_C _ _
  constructor
  · intro n
    rw [← hfu, ← denominator_map, coeff_map]
    apply eval_fixed_coeff G s hs b
    intro g
    change α g _ = _
    rw [← coeff_map, denominator_map, hu]
    exact congrArg (fun h : P[X][X] ↦ h.coeff n)
      (Equiv.prod_comp (MulAction.toPerm g : Equiv.Perm ι) (fun i ↦ C (u i) + X))
  · intro n j
    rw [← hfu, ← hfv, ← deformation_map, coeff_map]
    change ((deformation u v).coeff n |>.map f).coeff j ∈ _
    rw [coeff_map]
    apply eval_fixed_coeff G s hs b
    intro g
    change α g _ = _
    rw [← coeff_map]
    change (mapRingHom (α g) ((deformation u v).coeff n)).coeff j = _
    rw [← coeff_map, deformation_map, hu, hv]
    exact congrArg (fun h : P[X][X][X] ↦ (h.coeff n).coeff j)
      (Equiv.prod_comp (MulAction.toPerm g : Equiv.Perm ι)
        (fun i ↦ C (C (u i)) + X * C (X + C (v i))))

/-- The evaluation map e may choose a different coordinate over each
prime of R. Its restriction to the diagonal supplies the coefficient map. -/
theorem descend_equivariant [IsReduced R] [Algebra.IsIntegral B R]
    (hinj : Function.Injective (algebraMap B R)) (hs : SwanSeminormal B)
    (hf : ∀ (q : Ideal B) [q.IsPrime], PerfectField q.ResidueField)
    (e : (ι → P) →+* R)
    (he : ∀ a : P, (∀ g : G, g • a = a) → e (fun _ ↦ a) ∈ (algebraMap B R).range)
    (b : B) (x y : ι → P) (hb : e x = algebraMap B R b)
    (hx : ∀ (g : G) i, g • x i = x (g • i))
    (hy : ∀ (g : G) i, g • y i = y (g • i))
    (hc : ∀ i j, y i - y j ∈ (Ideal.span {x i - x j}).radical) :
    ∃ a : B, algebraMap B R a = e y := by
  let s := e.comp (algebraMap P (ι → P))
  obtain ⟨hd, hh⟩ := equivariant_coefficients s he b x y hx hy
  apply descend_collision hinj hs hf _ _ _ _ _ hd hh
  · have heq : (∏ i, (x - algebraMap P (ι → P) (x i))) = 0 := by
      ext i
      rw [Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))
    have h := congrArg e heq
    rw [_root_.map_prod, map_zero] at h
    simp only [_root_.map_sub, hb] at h
    exact h
  · intro i
    have hdiv (j : ι) : ∃ n : ℕ, x j - x i ∣ (y j - y i) ^ n := by
      obtain ⟨n, hn⟩ := hc j i
      exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
    choose n hn using hdiv
    let N := Finset.univ.sup n
    have H (j : ι) : x j - x i ∣ (y j - y i) ^ N :=
      (hn j).trans (pow_dvd_pow _ (Finset.le_sup (f := n) (Finset.mem_univ j)))
    choose t ht using H
    have h : (y - algebraMap P (ι → P) (y i)) ^ N =
        (x - algebraMap P (ι → P) (x i)) * t := funext ht
    have hm := congrArg e h
    rw [_root_.map_pow, _root_.map_mul, _root_.map_sub, _root_.map_sub, hb] at hm
    exact ⟨N, Ideal.mem_span_singleton.mpr ⟨e t, hm⟩⟩

end ScottishTwenty.Descent
