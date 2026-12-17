module
public import LocalPerfectoid.Questions.Q20.TailFixed
public import LocalPerfectoid.Questions.Q20.WildBranch
public import LocalPerfectoid.Questions.Q20.OrbitWeight

/-! # The wild branch correction in the reduced sequence quotient -/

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
include hg hζ in
lemma part_eigen (x : T) : j ζ * g (Tame.part g x ζ p) = Tame.part g x ζ p := by
  let F (i : ℕ) := j ζ ^ i * g^[i] x
  have hfm : F p = F 0 := by simp [F, hg, ← map_pow, hζ]
  unfold Tame.part
  rw [map_sum, mul_sum]
  change _ = ∑ i ∈ range p, F i
  calc
    _ = ∑ i ∈ range p, F (i + 1) := by
      apply sum_congr rfl
      intro i _
      rw [map_mul, map_pow, AlgHom.commutes, ← mul_assoc, ← pow_succ']
      simp only [F, Function.iterate_succ_apply']
    _ = _ := by
      apply add_right_cancel (b := F 0)
      exact (sum_range_succ' F p).symm.trans (by rw [sum_range_succ, hfm])

include hζ in
lemma unity : red p (fun _ ↦ j ζ) = (1 : Fibre p T) := by
  apply injective p
  rw [← map_pow, one_pow, ← map_one (red p)]
  congr 1
  ext n
  exact (map_pow j ζ p).symm.trans (by rw [hζ, map_one]; rfl)

include hζ in
lemma part_trace (x : ℕ → T) :
    red p (fun n ↦ Tame.part g (x n) ζ p) = (diff σ)^[p - 1] (red p x) := by
  have he : (fun n ↦ Tame.part g (x n) ζ p) =
      ∑ i ∈ range p, (fun _ : ℕ ↦ j ζ) ^ i * (fun n ↦ g^[i] (x n)) := by
    ext n
    exact (map_sum (Pi.evalRingHom (fun _ : ℕ ↦ T) n)
      (fun i : ℕ ↦ (fun _ : ℕ ↦ j ζ) ^ i * (fun k ↦ g^[i] (x k))) (range p)).symm
  rw [he, map_sum, ← trace p (zero p)]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_pow, unity ζ hζ, one_pow, one_mul, action_iterate]
  rfl

include hg hf hB hs hr hζ in
theorem correction [IsIntegralPerfectoid p S] (x : ℕ → T) :
    ∃ z : Fibre p T, σ (diff σ z) = diff σ z ∧
      ((diff σ z) ^ p) ^ (p ^ 3) = (r₀ ^ p) ^ (p ^ 3) *
        (t₀ ^ (p ^ 3 + 1) * ((diff σ)^[p - 1] (red p x)) ^ p) := by
  have := reduced p T
  let F := fun n ↦ Tame.part g (x n) ζ p
  choose y d h hy hd he hh hv using fun n ↦
    Branch.branch D g hg hf hB hs n ζ (r n) hζ (hr n) (F n)
      (part_eigen g hg ζ hζ (x n))
  have hd' : σ (red p d) = red p d := by
    rw [action_red, show (fun n ↦ g.toRingHom (d n)) =
      (fun _ : ℕ ↦ j ζ) * d from funext hd, map_mul, unity ζ hζ, one_mul]
  have hy' : diff σ (red p y) = r₀ * red p d := by
    rw [diff, action_red, ← map_sub, ← map_mul]
    exact congrArg (red p) (funext hy)
  have hh' : red p h ∣ (red p d) ^ p := by
    rw [← map_pow]; apply map_dvd
    choose b hb using hh
    exact ⟨b, funext hb⟩
  have he' : red p F * red p d = (red p h) ^ (p ^ 3 + 1) := by
    rw [← map_mul, ← map_pow]
    exact congrArg (red p) (funext he)
  have hv' : (red p h) ^ (p ^ 3 * p) = t₀ * (red p F) ^ p := by
    rw [← map_pow, ← map_pow, ← map_mul]
    exact congruent hv
  refine ⟨red p y, ?_, ?_⟩
  · rw [hy', map_mul, hd', fixed g p r]
  rw [hy', mul_pow, mul_pow, Branch.power hp.out.pos (pow_pos hp.out.pos _) he' hh' hv',
    ← part_trace g ζ hζ x]

end ScottishTwenty.Tail
end
