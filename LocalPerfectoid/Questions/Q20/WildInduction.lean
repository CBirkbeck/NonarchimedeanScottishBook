module
public import LocalPerfectoid.Questions.Q20.WildCoefficient
public import LocalPerfectoid.Questions.Q20.WildCosets

/-! # Uniform mixed-characteristic Frobenius from the fixed-point ideals -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation.Wild
open Function Finset Kummer TauCeti.Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {T S G B : Type} [CommRing T] [CommRing S]
    [Group G] [Fintype G] [MulSemiringAction G T] [Algebra S T]
local notation "I" => differences T
local notation "j" => algebraMap S T

private lemma weaken (D : Data p S) (e n a : ℕ) :
    stage D T e (n+a) ≤ stage D T (e+a) n := by
  apply le_trans _ (stage_le D n (Nat.le_add_right e a))
  intro d hd x
  obtain ⟨y,hy⟩ := hd x
  rw [Nat.add_comm n a,pow_add,pow_mul] at hy
  exact ⟨_,hy⟩

private lemma outside [DecidableEq G] (y : G → T) (U : Finset G)
    (s : G) (hs : s ∉ U) (D : Data p S) (e n a : ℕ)
    (he : cutoff y Uᶜ 1 * (y s - s • y s) ∈ stage D T e (n+a)) :
    ((cutoff y Uᶜ 1)^(p^n))^2 ∈ stage D T (e+a) n := by
  have hd : y s - s • y s ∣ cutoff y Uᶜ 1 := by
    rw [cutoff_one]
    exact dvd_prod_of_mem _ (mem_compl.mpr hs)
  apply weaken D
  apply Ideal.mem_of_dvd _ _ he
  rw [sq]
  exact mul_dvd_mul (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero))
    (hd.trans (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)))

variable [Algebra.IsInvariant S T G] [SMulCommClass G S T]
    [IsIntegralPerfectoid p S] {a m : ℕ} (hc : Fintype.card G = p^a*m) (hm : ¬p ∣ m)
    [CommRing B] [Algebra T B] [IsIntegrallyClosedIn T B]
    (hB : IsUnit (p:B)) (D : Data p S)

include hc hm hB in
private lemma cutoff_stage [DecidableEq G] (y : G → T) (U : Finset G) (ho : 1 ∈ U)
    (e n : ℕ) (hn : 0 < n)
    (hd : ∀ s ∈ U, ∀ x : T, cutoff y Uᶜ 1 * (x - s • x) ∈ stage D T e (n+a)) :
    ((cutoff y Uᶜ 1)^(p^n))^2 ∈ stage D T (e+a) n := by
  by_cases hm' : ∀ s ∈ U, ∀ t ∈ U, s*t ∈ U
  · by_cases hi : ∀ s ∈ U, s⁻¹ ∈ U
    · let H : Subgroup G := {
        carrier := U
        one_mem' := ho
        mul_mem' := fun hs ht ↦ hm' _ hs _ ht
        inv_mem' := fun hs ↦ hi _ hs }
      exact coset_power (stage D T e (n+a)) (fun s x hx ↦ stage_smul D _ _ s hx)
        U H (fun _ ↦ Iff.rfl) y hd n hn (j (D.t (e+a))) (divides D _)
        (fixed_root hc hm hB D e n)
    push Not at hi
    obtain ⟨s,hs,hs'⟩ := hi
    apply outside y U _ hs' D e n a
    simpa only [smul_inv_smul,← mul_neg,neg_sub] using
      (stage D T e (n+a)).neg_mem (hd s hs (s⁻¹ • y s⁻¹))
  push Not at hm'
  obtain ⟨s,hs,t,ht,hst⟩ := hm'
  apply outside y U _ hst D e n a
  rw [mul_smul,← sub_add_sub_cancel (y (s*t)) (t • y (s*t)) (s • t • y (s*t)),mul_add]
  exact (stage D T e (n+a)).add_mem (hd t ht _) (hd s hs _)

include hc hm hB in
set_option maxHeartbeats 750000 in
/-- The loss of precision is at most one p-part of the group order per
inductive step, independently of the requested depth of Frobenius. -/
theorem bound (h : Saturated p G T) (n : ℕ) (hn : 0 < n) (x : T) :
    Good (p^n) (j (D.t (Fintype.card G * a))) x := by
  classical
  have hU (U : Finset G) (ho : 1 ∈ U) (n : ℕ) (hn : 0 < n) :
      (∏ s ∈ Uᶜ, I s) ≤ stage D T (U.card*a) n := by
    induction U using Finset.strongInductionOn generalizing n with
    | _ U ih =>
      let e := (U.card-1)*a
      have he : U.card*a=e+a := by
        have hu := card_pos.mpr (show U.Nonempty from ⟨1,ho⟩)
        unfold e
        rw [← Nat.succ_mul,show (U.card-1).succ=U.card by omega]
      rw [he]
      apply prod_iter h _ n _ (p_mem D _ _)
      intro y
      apply cutoff_stage hc hm hB D y U ho e n hn
      intro s hs z
      by_cases hs' : s = 1
      · rw [hs',one_smul,sub_self,mul_zero]
        exact Ideal.zero_mem _
      have hh := ih (U.erase s) (erase_ssubset hs) (mem_erase.mpr ⟨Ne.symm hs',ho⟩)
        (n+a) (by omega)
      rw [compl_erase,prod_insert (show s ∉ Uᶜ from fun f ↦ (mem_compl.mp f) hs),
        mul_comm,card_erase_of_mem hs] at hh
      exact hh (Ideal.mul_mem_mul (cutoff_mem y Uᶜ) (Ideal.subset_span (Set.mem_range_self z)))
  have ht : (1:T) ∈ stage D T ((univ : Finset G).card*a) n :=
    hU univ (mem_univ _) n hn (by simp)
  simpa only [card_univ,one_mul] using ht x

include hB D in
theorem roots (h : Saturated p G T) : ∀ x : T, Good p (p:T) x := by
  obtain ⟨a,m,hm,hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Fintype.card_pos (α := G)).ne' p hp.out.ne_one
  let e := Fintype.card G * a
  apply Split.change_precision (u := j (D.t (e+1))) (dvd_refl _) _ (p^e)
  · rw [← map_pow,D.roots,← map_pow,← map_natCast j]
    exact map_dvd _ (D.dvd_t e)
  rw [← map_pow,D.roots]
  intro x
  simpa only [Good,e,pow_one] using bound hc hm hB D h 1 (by decide) x

end ScottishTwenty.Separation.Wild
end
