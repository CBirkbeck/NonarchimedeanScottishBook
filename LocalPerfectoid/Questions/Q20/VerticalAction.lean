module

public import LocalPerfectoid.Questions.Q20.VerticalIterate
public import LocalPerfectoid.Questions.Q20.TameAny

/-! # Wild involutions without inverting two -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Involution

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open Huber

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    [IsIntegralPerfectoid 2 S] (g : T →ₐ[S] T) (hg : ∀ x, g (g x) = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)

include hg hf in
theorem uniform_roots (hs : SwanSeminormal T) :
    ∃ n : ℕ, ∀ x : T, ∃ y : T, (2 : T) ∣ (x - y ^ 2) ^ (2 ^ n) := by
  let G : (ℕ → T) →ₐ[ℕ → S] (ℕ → T) :=
    { g.toRingHom.compLeft ℕ with
      commutes' := fun a ↦ funext fun n ↦ g.commutes (a n) }
  have hG (x : ℕ → T) : G (G x) = x := funext fun n ↦ hg (x n)
  have hF (x : ℕ → T) (hx : G x = x) :
      ∃ a : ℕ → S, x = algebraMap (ℕ → S) (ℕ → T) a := by
    choose a ha using fun n ↦ hf (x n) (congrFun hx n)
    exact ⟨a, funext ha⟩
  have hS : SwanSeminormal (ℕ → T) := by
    intro x y h
    choose z hz hz' using fun n ↦ hs (x n) (y n) (congrFun h n)
    exact ⟨z, funext hz, funext hz'⟩
  let J := Ideal.span ({2} : Set (ℕ → T))
  let ρ := Ideal.Quotient.mk J.radical
  have : IsReduced ((ℕ → T) ⧸ J.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp J.radical_isRadical
  have h₂ : (2 : (ℕ → T) ⧸ J.radical) = 0 := by
    rw [← map_ofNat ρ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_refl _)))
  by_contra! h
  choose x hx using h
  obtain ⟨y, hy⟩ := fibre_root G hG hF ρ h₂ hS x
  rw [← map_pow] at hy
  obtain ⟨n, hn⟩ := Ideal.Quotient.eq.mp hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hn
  exact hx n (y n) ((show (2 : T) ∣ (x n - (y n) ^ 2) ^ n from
    ⟨a n, congrFun ha n⟩).trans (pow_dvd_pow _ (Nat.lt_pow_self Nat.prime_two.one_lt).le))

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing 2 A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B
local notation "j" => algebraMap (S₀) (T₀)

/-- Perfectoid completion for an integral Swan extension with involution
and prescribed fixed ring. The base may have arbitrary 2-torsion. -/
theorem perfectoid_two (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (f : B →ₐ[A] B)
    (hfix : ∀ b : B, f b = b → ∃ a, b = algebraMap A B a)
    (h : ∀ z, f (f z) = z)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w 2 hw := by
  have h₁ : ∀ x : T₀, Tame.action f (Tame.action f x) = x :=
    fun x ↦ Subtype.ext (h _)
  have h₂ : ∀ x : T₀, Tame.action f x = x → ∃ a : S₀, x = j a := by
    intro x hx
    obtain ⟨a, ha⟩ := hfix x.val (congrArg Subtype.val hx)
    have ha' : IsIntegral (S₀) a := IsIntegral.tower_bot hi (by rw [← ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext (ha.trans (congrArg (algebraMap A B) hc.symm))⟩
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := 2) (R := A)
  have hd : j (π.rootPB 0) ∣ (2 : T₀) := by
    rw [← map_ofNat j]
    exact map_dvd _ ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans
      (by simpa using π.rootPB_pow_dvd 0))
  obtain ⟨n, hn⟩ := uniform_roots (Tame.action f) h₁ h₂ (Tame.swan_plus hs)
  apply Tame.completion_of_bound π w hw (N := n)
  intro b
  obtain ⟨c, hc⟩ := hn b
  exact ⟨c, hd.trans hc⟩

end ScottishTwenty.Involution
end
