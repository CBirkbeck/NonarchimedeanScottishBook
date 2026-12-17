module
public import LocalPerfectoid.Questions.Q20.TameOrbit
public import LocalPerfectoid.Questions.Q20.TracePrecision
public import LocalPerfectoid.Questions.Q20.TameAction
public import LocalPerfectoid.Questions.Q20.PrimeAction
public import LocalPerfectoid.Questions.Q20.CompletionCriterion

/-! # Arbitrary tame cyclic actions, without roots of unity in the base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer Fourier.Deep Polynomial

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] [Algebra S T]
    [Algebra T B] [IsIntegrallyClosedIn T B] {p m : ℕ} [hp : Fact p.Prime]
    [IsIntegralPerfectoid p S]
local notation "W" => AdjoinRoot (X ^ m - 1 : S[X])
local notation "j" => algebraMap S T

theorem cyclic_surjective (hB : IsUnit (p : B)) [IsReduced B] (hs : SwanSeminormal T)
    (g : T →ₐ[S] T) (hm : 0 < m) (hc : m.Coprime p) (hg : ∀ x, g^[m] x = x)
    (fix : ∀ x, g x = x → ∃ s : S, algebraMap S T s = x)
    [IsIntegralPerfectoid p (W)] :
    ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  obtain ⟨D⟩ := data_of_integral p S
  have hu : IsUnit (m : T) := by
    rw [← map_natCast j]
    exact (unit_order (S := S) hm hc).map _
  obtain ⟨R, _, _, _, _, z, hi, hR, hr, hw, hz⟩ := characters hB hm hu
  let L := lattice (m := m) T z
  have hs' : SwanSeminormal L := lattice_swan T z hR
  have := reduced_of_swan hs'
  obtain ⟨k, r, hk, he⟩ := indices hm hc
  let l := 2 * k
  let q := p ^ (l + 1)
  obtain ⟨ht, hq⟩ := powers he l (Nat.lt_pow_self hp.out.one_lt).le
  let N := (q + 1) * (k * p) + 1
  let n := N + 1
  let e := n + r
  let c := j (D.t n)
  let a := j (D.t e)
  let d := j (D.t (e + 1)) ^ r
  have hd : d ^ p = a ^ r := by
    unfold d a
    rw [← pow_mul, mul_comm r, pow_mul, ← map_pow, D.roots]
  have hd' : a ^ r ∣ c := by
    have h : c = a ^ (p ^ r) := by unfold c a e; rw [← map_pow, shift_pow]
    rw [h]
    exact pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le
  have hdc : d ^ p * c ∣ j (D.t N) := by
    rw [hd, ← D.roots N, map_pow]
    exact (mul_dvd_mul hd' (dvd_refl c)).trans (by rw [← sq]; exact pow_dvd_pow _ hp.out.two_le)
  apply Split.change_precision (u := j (D.t (n + 1))) (dvd_refl _) _ (p ^ n)
  · rw [← map_pow, D.roots, ← map_pow, ← map_natCast j]
    exact map_dvd _ (D.dvd_t n)
  rw [← map_pow, D.roots]
  intro b
  obtain ⟨φ, x, f, hφ, hx, hf⟩ := orbit_radical g hm hg fix z hw hz hu b
  obtain ⟨h, hh, hh'⟩ := sharp (extend D (algebraMap S (W))) f e (l + 1) (Nat.succ_pos _)
  have h₁ := map_dvd φ hh
  have h₂ := map_dvd φ hh'
  rw [map_pow, hf] at h₁
  change (φ (p : W)) ∣ φ (h ^ q - algebraMap S (W) (D.t e) * f) at h₂
  rw [map_natCast, map_sub, map_pow, map_mul, hφ, hf] at h₂
  obtain ⟨y, hy⟩ := fraction hs' hk he ht hq x (φ h) (algebraMap T L a) h₁ h₂
  rw [← map_pow] at hy
  obtain ⟨v, hv⟩ := trace_error z hz hi hs hr (a ^ r) b x y hx hy
  refine unscale (B := B) d c b (by
    unfold d
    rw [map_pow]
    exact (regular D j hB _).pow _) ⟨v, hdc.trans ?_⟩
  rw [hd]
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero N hp.out.ne_zero) (regular D j hB N)).mp
  have ht' := map_dvd j (D.t_dvd N)
  rw [map_pow, map_natCast] at ht'
  exact ht'.trans hv

section
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]
local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B

/-- Tame cyclic descent allows arbitrary stabilizers without assuming roots of unity. -/
theorem perfectoid_tame (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (g : B →ₐ[A] B)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
    (hm : 0 < m) (hc : m.Coprime p) (hg : ∀ z, g^[m] z = z)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  have h : ∀ x : T₀, (action g)^[m] x = x :=
    fun x ↦ Subtype.ext ((action_pow g x m).trans (hg _))
  have := root_perfectoid A hm.ne' hc
  have := reduced_of_swan hs
  apply (completion_iff_mod_p w hw hu).mpr
  apply cyclic_surjective hB (swan_plus hs) (action g) hm hc h
  intro x hx
  obtain ⟨a, ha⟩ := hf x.val (congrArg Subtype.val hx)
  have ha' : IsIntegral (S₀) a := IsIntegral.tower_bot hi (by rw [← ha]; exact x.property)
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
  exact ⟨c, Subtype.ext ((congrArg (algebraMap A B) hc).trans ha.symm)⟩

/-- All prime periods, including the residue characteristic. -/
theorem perfectoid_prime (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (g : B →ₐ[A] B)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
    (hm : m.Prime) (hg : ∀ z, g^[m] z = z)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  by_cases he : m = p
  · subst m
    exact Cyclo.perfectoid hu hs hi g hg hf w hw
  exact perfectoid_tame hu hs hi g hf hm.pos ((Nat.coprime_primes hm hp.out).mpr he) hg w hw

end
end ScottishTwenty.Tame
end
