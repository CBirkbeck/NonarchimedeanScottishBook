module
public import LocalPerfectoid.Questions.Q20.TameAction

/-! # A reduced quotient detecting uniform Frobenius precision

The quotient kills sequences eventually divisible by a single fixed
positive fractional power of p. The sequence of successively smaller
powers can still be divided out of the image of Frobenius.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail
open TauCeti.Perfectoid Kummer

variable (p : ℕ) (T : Type) [CommRing T]

def tailIdeal : Ideal (ℕ → T) where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, (p : T) ∣ x n}
  zero_mem' := ⟨0, fun _ _ ↦ dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, fun n hn ↦ dvd_add (hM n (le_max_left _ _ |>.trans hn))
      (hN n (le_max_right _ _ |>.trans hn))⟩
  smul_mem' := by
    rintro x y ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ dvd_mul_of_dvd_right (hN n hn) (x n)⟩

abbrev Fibre := (ℕ → T) ⧸ (tailIdeal p T).radical

theorem reduced : IsReduced (Fibre p T) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

variable {T}
abbrev red := Ideal.Quotient.mk (tailIdeal p T).radical

theorem zero : (p : Fibre p T) = 0 := by
  rw [← map_natCast (red p), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.le_radical (show (p : ℕ → T) ∈ tailIdeal p T from ⟨0, fun _ _ ↦ dvd_refl _⟩)

def action (g : T →+* T) : Fibre p T →+* Fibre p T :=
  Ideal.Quotient.lift _ ((red p).comp (g.compLeft ℕ)) (by
    rintro x ⟨m, N, hN⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine ⟨m, N, fun n hn ↦ ?_⟩
    have h := map_dvd g (show (p : T) ∣ (x n) ^ m from hN n hn)
    rw [map_natCast, map_pow] at h
    exact h)

theorem action_red (g : T →+* T) (x : ℕ → T) :
    action p g (red p x) = red p (fun n ↦ g (x n)) := rfl

theorem action_iterate (g : T →+* T) (x : ℕ → T) (i : ℕ) :
    (action p g)^[i] (red p x) = red p (fun n ↦ g^[i] (x n)) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, action_red]

theorem periodic (g : T →+* T) (hg : ∀ x, g^[p] x = x) (x : Fibre p T) :
    (action p g)^[p] x = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [action_iterate]
  simp only [hg]

variable {p} [hp : Fact p.Prime] {S B : Type} [CommRing S] [CommRing B]
    [Algebra T B] [IsIntegrallyClosedIn T B] (D : Data p S) (j : S →+* T)
    (hB : IsUnit (p : B))

include hB in
theorem eq_iff (x y : ℕ → T) : red p x = red p y ↔
    ∃ e N : ℕ, ∀ n ≥ N, j (D.t e) ∣ x n - y n := by
  rw [Ideal.Quotient.eq]
  constructor
  · rintro ⟨e, N, hN⟩
    refine ⟨e, N, fun n hn ↦ ?_⟩
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero e hp.out.ne_zero)
      (Tame.regular D j hB e)).mp
    have h := map_dvd j (D.t_dvd e)
    rw [map_natCast, map_pow] at h
    exact h.trans ((show (p : T) ∣ (x n - y n) ^ e from hN n hn).trans
      (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le))
  · rintro ⟨e, N, hN⟩
    refine ⟨p ^ e, N, fun n hn ↦ ?_⟩
    have h := map_dvd j (D.dvd_t e)
    rw [map_natCast, map_pow] at h
    exact h.trans (pow_dvd_pow_of_dvd (hN n hn) _)

include D j hB in
theorem uniform (h : ∀ x : Fibre p T, ∃ y, y ^ p = x) :
    ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  suffices ∃ n, ∀ x : T, Good p (j (D.t n)) x by
    obtain ⟨n, hn⟩ := this
    apply Split.change_precision (u := j (D.t (n + 1))) (dvd_refl _) _ (p ^ n)
    · rw [← map_pow, D.roots, ← map_pow, ← map_natCast j]
      exact map_dvd _ (D.dvd_t n)
    rw [← map_pow, D.roots]
    exact hn
  by_contra! hf
  choose x hx using hf
  obtain ⟨b, hb⟩ := h (red p x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow] at hb
  obtain ⟨e, N, hN⟩ := (eq_iff D j hB x _).mp hb.symm
  have hd : j (D.t (e + N)) ∣ j (D.t e) := by
    rw [← Fourier.Deep.shift_pow D e N, map_pow]
    exact dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)
  exact hx (e + N) ⟨y _, hd.trans (hN (e + N) (by omega))⟩

include hB in
/-- A diagonal root of p can be divided out of a p-th power in the quotient. -/
lemma unscale {x y : Fibre p T} (h : red p (fun n ↦ j (D.t n)) * x = y ^ p) :
    ∃ z : Fibre p T, z ^ p = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_pow, ← map_mul] at h
  obtain ⟨e, N, hN⟩ := (eq_iff D j hB _ _).mp h
  have hgood (n : ℕ) (hn : n ≥ max (e + 1) N) : Good p (j (D.t (e + 1))) (a n) := by
    have hd : j (D.t n) ∣ j (D.t (e + 1)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ n by omega)
      rw [← Fourier.Deep.shift_pow D (e + 1) k, map_pow]
      exact dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)
    apply Tame.unscale (B := B) (j (D.t (n + 1))) _ _ (Tame.regular D j hB _)
    rw [← map_pow, D.roots]
    refine ⟨b n, dvd_trans ?_ (hN n (by omega))⟩
    rw [← D.roots e, map_pow]
    exact (mul_dvd_mul hd (dvd_refl _)).trans (by rw [← sq]; exact pow_dvd_pow _ hp.out.two_le)
  have ht (n : ℕ) : ∃ z, n ≥ max (e + 1) N → j (D.t (e + 1)) ∣ a n - z ^ p := by
    by_cases hn : n ≥ max (e + 1) N
    · obtain ⟨z, hz⟩ := hgood n hn
      exact ⟨z, fun _ ↦ hz⟩
    exact ⟨0, fun h ↦ (hn h).elim⟩
  choose z hz using ht
  refine ⟨red p z, ?_⟩
  rw [← map_pow]
  exact ((eq_iff D j hB _ _).mpr ⟨e + 1, max (e + 1) N, hz⟩).symm

end ScottishTwenty.Tail
end
