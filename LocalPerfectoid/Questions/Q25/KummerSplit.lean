module
public import LocalPerfectoid.Questions.Q25.KummerApprox

/-! # Monomial coordinates and extraction by multiplication -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial IsUltrametricDist

variable {σ C F : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ

variable [Fintype σ] (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : F)‖
local notation "H" => pureField p φ
local notation "J" => σ → Fin p

def exponent (i : J) : N := Finsupp.equivFunOnFinite.symm (Fin.val ∘ i)

def mon (φ : MvPolynomial σ C →+* F) (i : J) : F := φ (monomial (exponent p i) 1)

omit hp in
theorem Gauss.mon_norm (G : Gauss φ) (i : J) : ‖mon p φ i‖ = 1 := by
  rw [mon, G.mono, norm_one]

theorem cross (G : Gauss φ) (i k : J) (h : i ≠ k) :
    (mon p φ i)⁻¹ * mon p φ k ∈ mixed p φ := by
  classical
  let f : T := monomial (exponent p i) 1
  let g : T := monomial (exponent p k) 1
  have he (j : J) (a : σ) : exponent p j a = (j a).val := by simp [exponent]
  have hd : Off p (f ^ (p - 1) * g) := by
    intro d
    simp only [f, g, monomial_pow, monomial_mul_monomial, coeff_monomial]
    refine ite_eq_right (fun h' ↦ h (funext fun a ↦ Fin.ext ?_))
    have hx := DFunLike.congr_fun h' a
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, he] at hx
    have ha := congrArg (fun x : ℕ ↦ (x + (i a).val)%p) hx
    have hi := (i a).isLt
    have hk := (k a).isLt
    rw [show (p - 1) * (i a).val + (k a).val + (i a).val = (k a).val + p * (i a).val by
      calc
        _ = (k a).val + (p - 1 + 1) * (i a).val := by ring
        _ = _ := by rw [Nat.sub_add_cancel hp.out.pos],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, add_comm (p * d a),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi] at ha
    exact ha.symm
  have hu : φ f ≠ 0 := norm_ne_zero_iff.mp ((G.mon_norm p i).trans_ne one_ne_zero)
  have hv : Pure p (f ^ p) := by rw [show f = _ from rfl, monomial_pow]; exact pure_monomial _ _
  refine ⟨f ^ p, f ^ (p - 1) * g, hv, hd, by rw [map_pow]; exact pow_ne_zero _ hu, ?_⟩
  change φ (f ^ p) * ((φ f)⁻¹ * φ g) = φ _
  rw [map_pow, map_mul, map_pow, ← mul_assoc]
  congr 1
  nth_rw 1 [← Nat.sub_add_cancel hp.out.pos]
  rw [pow_succ, mul_inv_cancel_right₀ hu]

variable [DecidableEq σ]

theorem extract (G : Gauss φ) (a : J → H) (i : J) :
    (mon p φ i)⁻¹ * (∑ j, (a j : F) * mon p φ j) - (a i : F) ∈ mixed p φ := by
  classical
  rw [mul_sum, ← add_sum_erase _ _ (mem_univ i)]
  have h : (mon p φ i)⁻¹ * ((a i : F) * mon p φ i) = (a i : F) := by
    rw [mul_comm (a i : F), inv_mul_cancel_left₀]
    exact norm_ne_zero_iff.mp ((G.mon_norm p i).trans_ne one_ne_zero)
  rw [h, add_sub_cancel_left]
  apply (mixed p φ).sum_mem
  intro j hj
  rw [mul_left_comm]
  exact mixed_mul (a j).property (cross p G i j (mem_erase.mp hj).1.symm)

theorem extract_le (G : Gauss φ) (a : J → H) (i : J) :
    ‖a i‖ ≤ ‖∑ j, (a j : F) * mon p φ j‖ := by
  have h := G.sep (a i).property (extract p G a i)
  rw [add_sub_cancel, norm_mul, norm_inv, G.mon_norm, inv_one, one_mul] at h
  exact h

theorem poly_split (f : T) :
    ∃ a : J → H, φ f = ∑ j, (a j : F) * mon p φ j := by
  classical
  have hm (d : N) : ∃ a : J → H, φ (monomial d (f.coeff d)) =
      ∑ j, (a j : F) * mon p φ j := by
    let i : J := fun k ↦ ⟨d k % p, Nat.mod_lt _ hp.out.pos⟩
    let q : N := Finsupp.equivFunOnFinite.symm (fun k ↦ d k / p)
    have he : p • q + exponent p i = d := by
      ext k
      simp [q, i, exponent, add_comm, Nat.mod_add_div]
    let b : H := ⟨φ (monomial (p • q) (f.coeff d)), (pure_monomial _ _).mem⟩
    refine ⟨fun j ↦ if j = i then b else 0, ?_⟩
    rw [sum_eq_single i]
    · simp only [ite_true, b, mon, ← map_mul, monomial_mul_monomial, mul_one, he]
    · intro j _ hji; simp [hji]
    · simp
  choose a ha using hm
  refine ⟨fun j ↦ ∑ d ∈ f.support, a d j, ?_⟩
  calc
    _ = ∑ d ∈ f.support, φ (monomial d (f.coeff d)) := by rw [← map_sum, ← f.as_sum]
    _ = ∑ d ∈ f.support, ∑ j, (a d j : F) * mon p φ j := sum_congr rfl fun i _ ↦ ha i
    _ = _ := by rw [sum_comm]; simp only [AddSubmonoidClass.coe_finsetSum, sum_mul]

theorem Gauss.split [IsUltrametricDist F] (G : Gauss φ) (hp0 : 0 < P) (hp1 : P < 1)
    (x : F) (hx : ‖x‖ ≤ 1) :
    ∃ a : J → H, (∀ j, ‖a j‖ ≤ 1) ∧ ‖x - ∑ j, (a j : F) * mon p φ j‖ ≤ P := by
  classical
  obtain ⟨d, n, hd, hn⟩ := G.approx x _ hp0
  obtain ⟨b, hb⟩ := poly_split (φ := φ) p (n * d ^ (p - 1))
  let q : H := ⟨φ (Kummer.digits p d), (digits_pure p d).mem⟩
  have hq : ‖(q : F)‖ = 1 := ((G.digits p d).norm hp1).trans (by rw [norm_pow, hd, one_pow])
  have hq₀ := norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero)
  let a : J → H := fun j ↦ b j / q
  have ha : (q : F) * (∑ j, (a j : F) * mon p φ j) = φ (n * d ^ (p - 1)) := by
    rw [hb, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc]
    change (q : F) * (↑(b i) / (q : F)) * _ = _
    rw [mul_div_cancel₀ _ hq₀]
  have hu : ‖x - ∑ j, (a j : F) * mon p φ j‖ ≤ P := by
    rw [← one_mul ‖x - _‖, ← hq, ← norm_mul, mul_sub, ha]
    apply (sub_trans (y := (φ d) ^ p * x)).trans
    refine max_le ?_ ?_
    · rw [← sub_mul, norm_mul, norm_sub_rev]
      have he := G.digits p d
      unfold Near at he
      rw [norm_pow, hd, one_pow, mul_one] at he
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans he
    · rw [map_mul, map_pow, show (φ d) ^ p * x = (φ d * x) * (φ d) ^ (p - 1) by
        rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel hp.out.pos],
        ← sub_mul, norm_mul, norm_pow, hd, one_pow, mul_one]
      exact hn
  refine ⟨a, fun j ↦ (extract_le p G a j).trans ?_, hu⟩
  ·
    have hv := norm_sub x (x - ∑ j, (a j : F) * mon p φ j)
    rw [sub_sub_cancel] at hv
    exact hv.trans (max_le hx (hu.trans hp1.le))

end ScottishTwentyFive.Eventual.Stable.Kummer
end
