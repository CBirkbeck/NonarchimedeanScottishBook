module
public import LocalPerfectoid.Questions.Q20.ContentOrders
public import LocalPerfectoid.Questions.Q20.SwanLimit

/-! # Divisibility of convergent sums over a perfectoid Tate ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology

variable {S : Type} [CommRing S] {a b : ℕ} {I : Type}

/-- Strict order eliminates the auxiliary exponent by Swan division. -/
lemma OrderCut.strict_dvd (hS : SwanSeminormal S) {d x : S}
    (h : OrderCut d (a + 1) b x) : d ^ (a + 1) ∣ x ^ b := by
  have : IsReduced S := reduced_of_swan hS
  obtain ⟨k, hk, h⟩ := h
  have hdiv : (d ^ (a + 1)) ^ (k * (a + 1) + 1) ∣ (x ^ b) ^ (k * (a + 1)) := by
    rw [← pow_mul, show (a + 1) * (k * (a + 1) + 1) = ((a + 1) * k + 1) * (a + 1) by ring,
      pow_mul d, ← pow_mul x, ← mul_assoc, pow_mul x]
    exact pow_dvd_pow_of_dvd h _
  obtain ⟨u, hu⟩ := hdiv
  obtain ⟨z, hz, _⟩ := hS.divide (Nat.mul_pos hk (Nat.succ_pos _)) hu
  exact ⟨z, hz.symm⟩

private lemma order_partial (hb : 0 < b) {d : S} (v : I → S)
    (hv : ∀ i, OrderCut d a b (v i)) (s : Finset I) :
    OrderCut d a b (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OrderCut.zero _ _ _ hb
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hv i).add hb ih

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
local notation "O" => powerBoundedSubring A

/-- If the products `D zᵢ` converge and `zᵢ` are power bounded, the products
`D zᵢ^N` converge for every `N`. Their limits provide exact quotients with
only one lost power of `D`. -/
theorem lose_one [IsUniform A] {ι : Type} [Nonempty ι] [SemilatticeSup ι]
    (D : A) (z : ι → O) {x : A} (hx : Tendsto (fun i ↦ D * (z i : A)) atTop (𝓝 x))
    (n : ℕ) : D ^ n ∣ x ^ (n + 1) := by
  classical
  let u (i : ι) := D * (z i : A) ^ (n + 1)
  have hc : CauchySeq u := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff,
      ← prod_atTop_atTop_eq]
    choose q hq using fun i j ↦ sub_dvd_pow_sub_pow (z i) (z j) (n + 1)
    have h₁ := (hx.comp (tendsto_snd (f := atTop))).sub
      (hx.comp (tendsto_fst (g := atTop)))
    rw [sub_self] at h₁
    apply Tendsto.congr _ (IsUniform.isBounded_powerBoundedSubring.tendsto_mul
      (b := fun ij : ι × ι ↦ (q ij.2 ij.1 : A)) h₁
      (Eventually.of_forall fun _ ↦ (q _ _).property))
    rintro ⟨i, j⟩
    change (D * (z j : A) - D * (z i : A)) * (q j i : A) =
      D * (z j : A) ^ (n + 1) - D * (z i : A) ^ (n + 1)
    rw [← mul_sub, ← mul_sub, mul_assoc]
    exact congrArg (D * ·) (congrArg (fun t : O ↦ (t : A)) (hq j i).symm)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, tendsto_nhds_unique (hx.pow (n + 1)) ?_⟩
  apply (hL.const_mul (D ^ n)).congr
  intro i
  unfold u
  rw [mul_pow, pow_succ D, mul_assoc]

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

include hp in
private lemma clear_null (c : I → A) (hc : Tendsto c cofinite (𝓝 0)) :
    ∃ e : Aˣ, ∀ i, (e : A) * c i ∈ O := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let e := π.unitRoot 0
  have ht : IsTopologicallyNilpotent (e : A) := by
    rw [show (e : A) = _ from π.coe_unitRoot 0]
    exact π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent
  have hu := (isOpen_powerBoundedSubring A).mem_nhds (zero_mem _)
  have hf := eventually_cofinite.mp (hc.eventually hu)
  have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ {i | c i ∉ O}, (e : A) ^ n * c i ∈ O := by
    apply hf.eventually_all.mpr
    intro i _
    have hi := ht.mul_const (c i)
    rw [zero_mul] at hi
    exact hi.eventually hu
  obtain ⟨n, hn⟩ := he.exists
  refine ⟨e ^ n, fun i ↦ ?_⟩
  rw [Units.val_pow_eq_pow_val]
  by_cases hi : c i ∈ O
  · exact (O).mul_mem (mem_powerBoundedSubring.mpr
      ((IsPowerBounded.of_isTopologicallyNilpotent ht).pow _)) hi
  · exact hn i hi

include hp in
private lemma integral_swan : SwanSeminormal (O) := by
  intro x y h
  obtain ⟨z, hz, hz'⟩ := Laurent.perfectoid_swan (p := p) (x : A) (y : A)
    (congrArg (fun t : O ↦ (t : A)) h)
  have hb : IsPowerBounded z := IsPowerBounded.of_pow (by decide : 2 ≠ 0)
    (by rw [hz]; exact mem_powerBoundedSubring.mp x.property)
  exact ⟨⟨z, mem_powerBoundedSubring.mpr hb⟩, Subtype.ext hz, Subtype.ext hz'⟩

include hp in
/-- The exponent witnessing this order is always `a+2`, independently of
the size of the family and of its individual orders of divisibility. -/
theorem order_series_dvd (d : O) (hb : 0 < b) (y : I → O)
    (hy : ∀ i, OrderCut d (a + 1) b (y i)) (c : I → A) (hc : Tendsto c cofinite (𝓝 0)) :
    (d : A) ^ (a * (a + 2) + 1) ∣ (∑' i, c i * (y i : A)) ^ (b * (a + 2)) := by
  classical
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  obtain ⟨e, he⟩ := clear_null (p := p) c hc
  let v (i : I) : O := (⟨(e : A) * c i, he i⟩ : O) * y i
  have hv (i : I) : OrderCut d (a + 1) b (v i) := (hy i).factor (dvd_mul_left _ _)
  choose z hz using fun s : Finset I ↦
    (order_partial hb v hv s).strict_dvd (integral_swan (p := p))
  have hs : Summable (fun i ↦ c i * (y i : A)) :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
      (IsUniform.isBounded_powerBoundedSubring.tendsto_mul hc
        (Eventually.of_forall fun i ↦ (y i).property))
  have ht : Tendsto (fun s ↦ (d : A) ^ (a + 1) * (z s : A)) atTop
      (𝓝 (((e : A) * ∑' i, c i * (y i : A)) ^ b)) := by
    apply ((hs.hasSum.const_mul (e : A)).pow b).congr
    intro s
    rw [Finset.mul_sum]
    have h := congrArg (O).subtype (hz s)
    rw [map_pow, map_sum, map_mul, map_pow] at h
    refine Eq.trans ?_ h
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (mul_assoc (e : A) (c i) (y i : A)).symm
  have hd := lose_one _ z ht (a + 1)
  rw [← pow_mul, ← pow_mul, mul_pow] at hd
  rw [show a * (a + 2) + 1 = (a + 1) * (a + 1) by ring]
  exact (e.isUnit.pow _).dvd_mul_left.mp hd

include hp in
theorem order_series (d : O) (hb : 0 < b) (y : I → O)
    (hy : ∀ i, OrderCut d (a + 1) b (y i)) (c : I → A) (hc : Tendsto c cofinite (𝓝 0)) :
    OrderCut (d : A) a b (∑' i, c i * (y i : A)) :=
  ⟨a + 2, Nat.succ_pos _, order_series_dvd (p := p) d hb y hy c hc⟩

end ScottishTwenty.Content
end
