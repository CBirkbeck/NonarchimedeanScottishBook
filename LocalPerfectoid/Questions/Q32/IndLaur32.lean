module

public import LocalPerfectoid.Questions.Q32.Desc32Tower
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-!
# Dominant terms on a finite Laurent refinement

On a complete Tate algebra over a nontrivially valued field, a monic
polynomial becomes a unit throughout a small open annulus after passing
to the leaves of a finite Laurent cover. The annulus may vary by leaf.
No uniformity of the algebra is needed.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.IndLaur32

open Topology Filter TauCeti.Huber TauCeti.Perfectoid Polynomial
open Desc32 SplitNil LocalPerfectoid.Sparse

section Shifts
variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

include p in
theorem norm_between {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s := by
  obtain ⟨a,ha,ha'⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := K)
    ((one_lt_div hr).mpr hrs)
  obtain ⟨n,hn,hn'⟩ := exists_mem_Ico_zpow hr ha
  refine ⟨a^(n+1),?_⟩
  rw [norm_zpow]
  refine ⟨hn',?_⟩
  have h0 : 0 < ‖a‖ := lt_trans zero_lt_one ha
  rw [zpow_add_one₀ h0.ne']
  exact (mul_le_mul_of_nonneg_right hn h0.le).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hr).mp ha'))

include p in
/-- Every open annulus contains infinitely many distinct scalar norms. -/
theorem shifts {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ δ : ℕ → K, StrictMono (fun n => ‖δ n‖) ∧ ∀ n, r < ‖δ n‖ ∧ ‖δ n‖ < s := by
  let S := {x : K // r < ‖x‖ ∧ ‖x‖ < s}
  have hs (x : S) : ∃ y : S, ‖x.val‖ < ‖y.val‖ := by
    obtain ⟨y,hy,hy'⟩ := norm_between K p (hr.trans x.property.1) x.property.2
    exact ⟨⟨y,x.property.1.trans hy,hy'⟩,hy⟩
  choose g hg using hs
  obtain ⟨x,hx⟩ := norm_between K p hr hrs
  let u : ℕ → S := Nat.rec (motive := fun _ => S) ⟨x,hx⟩ (fun _ z => g z)
  exact ⟨fun n => (u n).val, strictMono_nat_of_lt_succ (fun n => hg (u n)),fun n => (u n).property⟩

end Shifts

variable {K : Type} [NontriviallyNormedField K]

section Bounds
variable {W Y : Type} [CommRing W] [TopologicalSpace W] [CommRing Y] [TopologicalSpace Y]

/-- Upper and lower estimates are divisibility assertions with
power-bounded quotients. -/
def Upper (h : K →+* W) (x : W) (a : K) : Prop :=
  ∃ v : W, IsPowerBounded v ∧ x = v * h a

def Lower (h : K →+* W) (x : W) (a : K) : Prop :=
  ∃ v : W, IsPowerBounded v ∧ x * v = h a

variable [IsTopologicalRing W] [IsTateRing W] [IsTopologicalRing Y]
    {h : K →+* W} {x : W} {a : K}

theorem Upper.map (u : Upper h x a) (g : W →+* Y) (hg : Continuous g) :
    Upper (g.comp h) (g x) a := by
  obtain ⟨v,hv,rfl⟩ := u
  exact ⟨g v,hv.map_of_isTateRing hg.continuousAt,map_mul g _ _⟩

theorem Lower.map (u : Lower h x a) (g : W →+* Y) (hg : Continuous g) :
    Lower (g.comp h) (g x) a := by
  obtain ⟨v,hv,he⟩ := u
  exact ⟨g v,hv.map_of_isTateRing hg.continuousAt,by rw [← map_mul,he];rfl⟩

omit [IsTateRing W] in
theorem positive (h : K →+* W) (x : W) (a : K) (ha : a ≠ 0)
    (Q : PairOfDefinition W) :
    let c := pos (x * h a⁻¹)
    Upper ((c.ι Q).comp h) (c.ι Q x) a := by
  let c := pos (x * h a⁻¹)
  have hb := c.isPowerBounded_fraction Q (x * h a⁻¹) (by simp [c,pos])
  have hi : (↑(c.isUnit_ι Q).unit⁻¹ : c.model Q) = 1 := by
    apply (c.isUnit_ι Q).mul_left_cancel
    rw [(c.isUnit_ι Q).mul_val_inv,mul_one]
    exact (map_one (c.ι Q)).symm
  rw [hi,mul_one] at hb
  refine ⟨_,hb,?_⟩
  rw [RingHom.comp_apply,← map_mul,mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,mul_one]

omit [IsTateRing W] in
theorem negative (h : K →+* W) (x : W) (a : K)
    (Q : PairOfDefinition W) (ha : a ≠ 0) :
    let c := neg (x * h a⁻¹)
    Lower ((c.ι Q).comp h) (c.ι Q x) a := by
  let c := neg (x * h a⁻¹)
  have hb := c.isPowerBounded_fraction Q 1 (by simp [c,neg])
  rw [map_one,one_mul] at hb
  have he : c.ι Q x = c.ι Q c.den * c.ι Q (h a) := by
    change _ = c.ι Q (x * h a⁻¹) * _
    rw [← map_mul,mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,mul_one]
  refine ⟨_,hb,?_⟩
  rw [he,mul_right_comm,(c.isUnit_ι Q).mul_val_inv,one_mul,RingHom.comp_apply]

omit [IsTateRing W] [IsTopologicalRing W] in
theorem Lower.unit (u : Lower h x a) (ha : a ≠ 0) : IsUnit x := by
  obtain ⟨v,_,he⟩ := u
  have hv : IsUnit (x*v) := he.symm ▸ (isUnit_iff_ne_zero.mpr ha).map h
  exact isUnit_of_mul_isUnit_left hv

omit [IsTateRing W] [IsTopologicalRing W] in
theorem compare_terms {y : W} {b : K} (hh : Continuous h)
    (l : Lower h x a) (u : Upper h y b) (δ : K) (n i : ℕ)
    (hsmall : ‖b‖ * ‖δ‖ ^ i < ‖a‖ * ‖δ‖ ^ n) :
    ∃ t : W, IsTopologicallyNilpotent t ∧ y * h δ ^ i = x * h δ ^ n * t := by
  have hn : 0 < ‖a * δ ^ n‖ := by
    rw [norm_mul,norm_pow]
    exact lt_of_le_of_lt (by positivity) hsmall
  let c := b * δ^i / (a * δ^n)
  have hc : ‖c‖ < 1 := by
    dsimp only [c]
    rw [norm_div,div_lt_one hn,
      norm_mul,norm_mul,norm_pow,norm_pow]
    exact hsmall
  have he : (a * δ^n) * c = b * δ^i := mul_div_cancel₀ _ (norm_pos_iff.mp hn)
  obtain ⟨v,hv,hx⟩ := l
  obtain ⟨w,hw,rfl⟩ := u
  have ht : IsTopologicallyNilpotent c := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc
  refine ⟨v*w*h c,(hv.mul hw).isTopologicallyNilpotent_mul (ht.map hh),?_⟩
  calc
    _ = w * h (b * δ^i) := by rw [map_mul,map_pow,mul_assoc]
    _ = w * (x * v * h δ ^ n * h c) := by rw [← he,map_mul,map_mul,map_pow,hx]
    _ = _ := by ring

end Bounds

section Dominant

variable {E W : Type} [CommRing E] [UniformSpace E] [IsTopologicalRing E] [IsTateRing E]
    [CommRing W] [UniformSpace W] [IsTopologicalRing W] [IsTateRing W]
    [IsUniformAddGroup W] [CompleteSpace W] [T2Space W]

theorem bound_coeffs [IsUltrametricDist K] (h : K →+* E) (hh : Continuous h) (f : E[X]) :
    ∃ M : K, M ≠ 0 ∧ ∀ i ∈ Finset.range (f.natDegree + 1), Upper h (f.coeff i) M := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (f.natDegree + 1),
      IsPowerBounded ((h π)^n * f.coeff i) := by
    apply (Finset.eventually_all _).mpr
    intro i _
    have hu := (IsPseudoUniformizer.map hh hπ).isTopologicallyNilpotent.mul_const (f.coeff i)
    rw [zero_mul] at hu
    filter_upwards [hu.eventually_mem ((isOpen_powerBoundedSubring E).mem_nhds (zero_mem _))] with m hm
    exact mem_powerBoundedSubring.mp hm
  obtain ⟨n,hn⟩ := ht.exists
  have h0 := pow_ne_zero n hπ.isUnit.ne_zero
  refine ⟨(π^n)⁻¹,inv_ne_zero h0,fun i hi => ⟨_, hn i hi,?_⟩⟩
  rw [mul_right_comm,← map_pow,← map_mul,mul_inv_cancel₀ h0,map_one,one_mul]

omit [IsUniformAddGroup W] [CompleteSpace W] [T2Space W] [IsTateRing W] in
private theorem negligible_sum [NonarchimedeanAddGroup W] (x : W) (u : ℕ → W)
    (S : Finset ℕ) (h : ∀ i ∈ S, ∃ t, IsTopologicallyNilpotent t ∧ u i = x * t) :
    ∃ t, IsTopologicallyNilpotent t ∧ (∑ i ∈ S, u i) = x * t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,IsTopologicallyNilpotent.zero,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,ea⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨b,hb,eb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨a+b,isTopologicallyNilpotent_add ha hb,by rw [Finset.sum_insert hi,ea,eb,mul_add]⟩

omit [UniformSpace E] [IsTopologicalRing E] [IsTateRing E] in
private theorem dominant (h : K →+* E) (j : E →+* W)
    (hh : Continuous (j.comp h)) (f : E[X]) (n : ℕ) (hn : n ≤ f.natDegree)
    {a b M : K} (ha : a ≠ 0) (hM : M ≠ 0)
    (hl : Lower (j.comp h) (j (f.coeff n)) a)
    (hu : ∀ i < n, Upper (j.comp h) (j (f.coeff i)) b)
    (hv : ∀ i ∈ Finset.range (f.natDegree+1), Upper (j.comp h) (j (f.coeff i)) M)
    {r : ℝ} (hr : 0 < r) (hb : ‖b‖ < ‖a‖ * r^n) (δ : K)
    (hδ : r < ‖δ‖) (hδ1 : ‖δ‖ < 1) (hδ2 : ‖δ‖ < ‖a‖ / ‖M‖) :
    IsUnit (j (f.eval (h δ))) := by
  let k := j.comp h
  let S := Finset.range (f.natDegree+1)
  let u := fun i : ℕ => j (f.coeff i) * k δ ^ i
  have ht : ∀ i ∈ S.erase n, ∃ t, IsTopologicallyNilpotent t ∧ u i = u n * t := by
    intro i hi
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    rcases lt_or_gt_of_ne hne with hi | hi
    · apply compare_terms hh hl (hu i hi)
      calc
        _ ≤ ‖b‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hδ1.le)
        _ < ‖a‖ * r^n := hb
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hδ.le _) (norm_nonneg _)
    · apply compare_terms hh hl (hv i hmem)
      calc
        _ ≤ ‖M‖ * ‖δ‖ ^ (n+1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hδ1.le hi) (norm_nonneg _)
        _ = ‖δ‖ * ‖M‖ * ‖δ‖ ^ n := by rw [pow_succ];ring
        _ < _ := mul_lt_mul_of_pos_right ((lt_div_iff₀ (norm_pos_iff.mpr hM)).mp hδ2)
          (pow_pos (hr.trans hδ) _)
  obtain ⟨t,ht,he⟩ := negligible_sum (u n) u (S.erase n) ht
  have hu' : IsUnit (u n) :=
    (hl.unit ha).mul (IsUnit.pow n ((isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (hr.trans hδ))).map k))
  rw [eval_eq_sum_range,map_sum]
  simp only [map_mul,map_pow]
  change IsUnit (∑ i ∈ S, u i)
  rw [← Finset.add_sum_erase S u (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)),he,
    ← mul_one_add]
  exact hu'.mul ht.isUnit_one_add

end Dominant

section Cover

variable [IsUltrametricDist K] {E : Type} [CommRing E] [UniformSpace E] [IsTopologicalRing E]
    [IsTateRing E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]

set_option maxHeartbeats 1100000 in
/-- Laurent induction on a monic polynomial. At each branch where coefficient
number n admits a lower bound a, test the lower coefficients against a
common small threshold b. A negative chart gives a lower bound at a strictly
smaller index. On the remaining chart the nth term dominates. -/
theorem test
    (P : ∀ {W : Type} [CommRing W] [UniformSpace W], (E →+* W) → Prop)
    (h : K →+* E) (hh : Continuous h) (f : E[X]) (hf : f.Monic) (ε : ℝ) (he : 0 < ε)
    (step : ∀ {W : Type} [CommRing W] [UniformSpace W] [IsTopologicalRing W] [IsTateRing W]
      (j : E →+* W), Continuous j → Tower (RingHom.id E) j →
      ∀ (Q : PairOfDefinition W) (x : W),
        P (((pos x).ι Q).comp j) → P (((neg x).ι Q).comp j) → P j)
    (leaf : ∀ {W : Type} [CommRing W] [UniformSpace W] [IsTopologicalRing W] [IsTateRing W]
      (j : E →+* W), Continuous j → Tower (RingHom.id E) j →
      ∀ (r s : ℝ), 0 < r → r < s → s ≤ ε →
        (∀ δ : K, r < ‖δ‖ → ‖δ‖ < s → IsUnit (j (f.eval (h δ)))) → P j) :
    P (RingHom.id E) := by
  obtain ⟨M,hM,hu⟩ := bound_coeffs h hh f
  have good (n : ℕ) (hn : n ≤ f.natDegree) : ∀ (a : K), a ≠ 0 →
      ∀ {W : Type} [CommRing W] [UniformSpace W] [IsTopologicalRing W] [IsTateRing W]
        (j : E →+* W), Continuous j → Tower (RingHom.id E) j →
        Lower (j.comp h) (j (f.coeff n)) a → P j := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha
      let s := min ε (min 1 (‖a‖ / ‖M‖))
      have hs : 0 < s := lt_min he (lt_min zero_lt_one
        (div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hM)))
      obtain ⟨r,hr,hrs⟩ := exists_between hs
      obtain ⟨b,hb,hb'⟩ := NormedField.exists_norm_lt K
        (mul_pos (norm_pos_iff.mpr ha) (pow_pos hr n))
      have cases (m : ℕ) (hm : m ≤ n) : ∀ {W : Type} [CommRing W] [UniformSpace W]
          [IsTopologicalRing W] [IsTateRing W] (j : E →+* W), Continuous j →
          Tower (RingHom.id E) j → Lower (j.comp h) (j (f.coeff n)) a →
          (∀ i, m ≤ i → i < n → Upper (j.comp h) (j (f.coeff i)) b) → P j := by
        induction m with
        | zero =>
          intro W _ _ _ _ j hj ht hl hub
          have _ := ht.complete
          have _ := ht.addGroup
          have _ := ht.hausdorff
          apply leaf j hj ht r s hr hrs (min_le_left _ _)
          intro δ hδ hδ'
          obtain ⟨_,hδ1,hδ2⟩ := (show ‖δ‖ < ε ∧ ‖δ‖ < 1 ∧ ‖δ‖ < ‖a‖ / ‖M‖ by
            simpa only [s, lt_min_iff] using hδ')
          exact dominant h j (hj.comp hh) f n hn ha hM hl (fun i => hub i (Nat.zero_le i))
            (fun i hi => (hu i hi).map j hj) hr hb' δ hδ hδ1 hδ2
        | succ m prev =>
          intro W _ _ _ _ j hj ht hl hub
          obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := W)
          let x := j (f.coeff m) * j.comp h b⁻¹
          apply step j hj ht Q x
          · apply prev (Nat.le_of_succ_le hm) _ (((pos x).continuous_ι Q).comp hj) (ht.chart Q _)
              (hl.map _ ((pos x).continuous_ι Q))
            intro i hi hi'
            rcases hi.eq_or_lt with rfl | hi
            · exact positive (j.comp h) _ b (norm_pos_iff.mp hb) Q
            · exact (hub i hi hi').map _ ((pos x).continuous_ι Q)
          · exact ih m hm ((Nat.le_of_succ_le hm).trans hn) b (norm_pos_iff.mp hb) _
              (((neg x).continuous_ι Q).comp hj) (ht.chart Q _)
              (negative (j.comp h) _ b Q (norm_pos_iff.mp hb))
      intro W _ _ _ _ j hj ht hl
      exact cases n le_rfl j hj ht hl (fun _ hi hi' => False.elim (hi'.not_ge hi))
  apply good f.natDegree le_rfl 1 one_ne_zero (RingHom.id E) continuous_id .base
  refine ⟨1,isPowerBounded_one,?_⟩
  rw [mul_one,coeff_natDegree,hf.leadingCoeff,map_one,map_one]

end Cover
end LocalPerfectoid.ScottishBook.IndLaur32
