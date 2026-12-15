module
public import LocalPerfectoid.Questions.Q20.First

/-! # Simultaneous Kummer and cyclotomic splittings at every positive level -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Node
open ScottishTwenty.Fourier

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
   {D : Data p S} (N : Node D R) [Nontrivial R] (hR : IsUnit (p:R))
   (κ : S) (hκ : κ*((p:S)-1) = 1)
   {B : Type*} [CommRing B] [Algebra S B]
   (ρ : R →+* B) (hρ : ∀ a, ρ (algebraMap S R a) = algebraMap S B a)
   (φ : PadicAlgCl p →+* B) (Z : Roots p (PadicAlgCl p))
local notation "μ" => algebraMap S R

/-- Index zero is the first positive layer of degree p. -/
def grow : ℕ → Node D R
  | 0 => N
  | n+1 => (grow n).next (n+1)

def basic (D : Data p S) (hR : IsUnit (p:R)) (u : Sˣ) : Node D R :=
  (start D hR u).next 0

include hρ in
theorem split_basic (u : Sˣ) (n : ℕ) (W : B) (hW : W^(p^(n+1)) = ρ (μ u.val)) :
    Split Z ((basic D hR u).grow n) (n+1) False ρ φ W := by
  induction n generalizing W with
  | zero =>
    have ha := split_start D hR ρ φ Z u
    rw [← hW,pow_one] at ha
    exact ha.step hρ
  | succ n ih =>
    apply Split.step hρ
    exact ih (W^p) (by rw [← pow_mul,← pow_succ',hW])

include hρ hκ in
theorem split_scalar (n : ℕ) :
    Split Z ((cyclo D hR κ).grow n) (n+1) True ρ φ 1 := by
  induction n with
  | zero => exact split_cyclo D hR κ hκ ρ hρ φ Z
  | succ n ih =>
    apply Split.step hρ
    simpa using ih

end ScottishTwenty.Kummer.Node
end
