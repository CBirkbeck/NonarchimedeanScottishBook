module
public import LocalPerfectoid.Questions.Q20.TailBranch
import Mathlib.Tactic.Ring

/-! # Frobenius for a prime order action with a cyclotomic parameter -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail
open Finset Kummer Orbit TauCeti.Perfectoid

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] [Algebra S T]
    [Algebra T B] [IsIntegrallyClosedIn T B] {p : ℕ} [hp : Fact p.Prime]
    (D : Data p S) (g : T →ₐ[S] T) (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (hB : IsUnit (p : B)) (hs : SwanSeminormal T)
    (ζ : S) (hζ : ζ ^ p = 1) (r : ℕ → S) (hr : ∀ n, ζ - 1 = scale D.t n * r n)
local notation "j" => algebraMap S T
local notation "σ" => action p g.toRingHom
local notation "t₀" => red p (fun n ↦ j (D.t n))
local notation "r₀" => red p (fun n ↦ j (r n))

omit hp in
lemma many {R : Type} [CommRing R] {p : ℕ} (t : R)
    (h : ∀ x y, t * x = y ^ p → ∃ z, z ^ p = x)
    (n : ℕ) (x y : R) (hy : t ^ n * x = y ^ p) : ∃ z, z ^ p = x := by
  induction n generalizing y with
  | zero => exact ⟨y, by simpa using hy.symm⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hy
    obtain ⟨b, hb⟩ := h _ _ hy
    exact ih b hb.symm

include hB in
lemma saturation (hd : ∀ n, r n ∣ D.t n) (x y : Fibre p T)
    (hy : (r₀ ^ p * t₀ ^ 2) ^ p * x = y ^ p) : ∃ z, z ^ p = x := by
  have he : r₀ ∣ t₀ := by
    choose a ha using hd
    apply map_dvd
    exact ⟨fun n ↦ j (a n), funext fun n ↦ (congrArg j (ha n)).trans (map_mul _ _ _)⟩
  obtain ⟨c, hc⟩ : r₀ ^ p * t₀ ^ 2 ∣ t₀ ^ (p + 2) := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd he p) (dvd_refl _)
  apply many t₀ (fun _ _ h ↦ unscale D j hB h) ((p + 2) * p) x (c * y)
  rw [pow_mul, hc, mul_pow, mul_pow c y, ← hy]
  ring

include hg hf hB hs hr hζ in
theorem perfect [IsIntegralPerfectoid p S] (hd : ∀ n, r n ∣ D.t n) :
    ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  have := reduced p T
  have ht : σ t₀ = t₀ := fixed g p D.t
  have hv : σ r₀ = r₀ := fixed g p r
  have hi := invariants D g hg hf
  apply uniform D j hB
  apply Orbit.surjective p (zero p) σ (periodic p _ hg) hi ((r₀ ^ p * t₀ ^ 2) ^ p)
    (by rw [map_pow, map_mul, map_pow, map_pow, ht, hv]) (saturation D hB r hd)
  intro c hc m hm hm'
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (c ^ (p - 1))
  obtain ⟨z, hz, he⟩ := correction D g hg hf hB hs ζ hζ r hr x
  change red p x = _ at hx
  rw [hx, top_pow _ _ hc] at he
  obtain ⟨w, hw, hw'⟩ := weight p (zero p) σ hi t₀ r₀ (diff σ c) (diff σ z)
    ht hv hc hz he m hm hm'
  exact ⟨z, w, hz, hw, hw'⟩

end ScottishTwenty.Tail
end
