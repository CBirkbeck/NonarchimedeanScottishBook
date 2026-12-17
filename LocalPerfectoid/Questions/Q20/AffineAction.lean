module

public import LocalPerfectoid.Questions.Q20.AffineOrbit
public import LocalPerfectoid.Questions.Q20.TameAny

/-! # Uniform Frobenius for cyclic actions in arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
  (D : Data p S)

open Finset
variable {T : Type} [CommRing T] [Algebra S T] (g : T →ₐ[S] T)
    (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (ζ : S) (hz : ζ ^ p = 1) (hv : Associated ((1 - ζ) ^ (p - 1)) (p : S))

local notation "j" => algebraMap S T

open Orbit

variable (hζ : ∑ i ∈ range p, ζ ^ i = 0)
    {R : Type} [CommRing R] [IsReduced R] (ρ : T →+* R) (h₀ : (p : R) = 0)
    (σ : R →+* R) (hσ : ∀ x, σ (ρ x) = ρ (g x))

include hg hf hz hv hζ in
/-- One exponent works for all elements of the Swan algebra, including
when p is a zero divisor. -/
theorem uniform_roots (hs : SwanSeminormal T) :
    ∃ n : ℕ, ∀ x : T, ∃ y : T, (p : T) ∣ (x - y ^ p) ^ (p ^ n) := by
  let G : (ℕ → T) →ₐ[ℕ → S] (ℕ → T) :=
    { g.toRingHom.compLeft ℕ with
      commutes' := fun a ↦ funext fun n ↦ g.commutes (a n) }
  have hG (x : ℕ → T) : G^[p] x = x := by
    have H (n i : ℕ) : (G^[n] x) i = g^[n] (x i) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g]
        exact congrArg g ih
    exact funext fun i ↦ (H p i).trans (hg _)
  have hF (x : ℕ → T) (hx : G x = x) :
      ∃ a : ℕ → S, x = algebraMap (ℕ → S) (ℕ → T) a := by
    choose a ha using fun n ↦ hf (x n) (congrFun hx n)
    exact ⟨a, funext ha⟩
  have hS : SwanSeminormal (ℕ → T) := by
    intro x y h
    choose z hz hz' using fun n ↦ hs (x n) (y n) (congrFun h n)
    exact ⟨z, funext hz, funext hz'⟩
  let j₀ := Pi.constRingHom ℕ S
  have hz' : j₀ ζ ^ p = 1 := by rw [← map_pow, hz, map_one]
  have hv' := hv.map j₀
  rw [map_pow, map_sub, map_one, map_natCast] at hv'
  have hζ' : ∑ i ∈ range p, j₀ ζ ^ i =0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg j₀ hζ
  obtain ⟨D⟩ := data_of_integral p S
  have := Tail.reduced p T
  let v := Tail.action p g.toRingHom
  let π := Tail.red p (T := T)
  have h := orbit G hG hF (j₀ ζ) hz' hv' hζ' π (Tail.zero p) v (fun _ ↦ rfl)
    (Tail.invariants D g hg hf) hS Ideal.Quotient.mk_surjective (Tail.periodic p _ hg)
  by_contra! hbad
  choose x hx using hbad
  obtain ⟨b, hb⟩ := h (π x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change π y ^ p = π x at hb
  rw [← map_pow] at hb
  obtain ⟨n, N, hN⟩ := Ideal.Quotient.eq.mp hb.symm
  have h₁ : (p : T) ∣ (x (n + N) - y (n + N) ^ p) ^ n := hN _ (Nat.le_add_left _ _)
  exact hx (n + N) (y _) (h₁.trans (pow_dvd_pow _
    ((Nat.le_add_right _ _).trans (Nat.lt_pow_self hp.out.one_lt).le)))

open Huber

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B
local notation "j₁" => algebraMap (S₀) (T₀)

/-- Wild cyclic actions of period p in the presence of a cyclotomic
parameter, without any regularity or invertibility assumption on p. -/
theorem perfectoid_cyclic (ξ : S₀) (hξ : ξ ^ p = 1)
    (hperiod : Associated ((1 - ξ) ^ (p - 1)) (p : S₀)) (hgeom : ∑ n ∈ range p, ξ ^ n = 0)
    (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (f : B →ₐ[A] B)
    (hfix : ∀ b : B, f b = b → ∃ a, b = algebraMap A B a)
    (h : ∀ z, f^[p] z = z)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have h₁ : ∀ x : T₀, (Tame.action f)^[p] x = x :=
    fun x ↦ Subtype.ext ((Tame.action_pow f x p).trans (h _))
  have h₂ : ∀ x : T₀, Tame.action f x = x → ∃ a : S₀, x = j₁ a := by
    intro x hx
    obtain ⟨a, ha⟩ := hfix x.val (congrArg Subtype.val hx)
    have ha' : IsIntegral (S₀) a := IsIntegral.tower_bot hi (by rw [← ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext (ha.trans (congrArg (algebraMap A B) hc.symm))⟩
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  have hd : j₁ (π.rootPB 0) ∣ (p : T₀) := by
    rw [← map_natCast (j₁)]
    exact map_dvd _ ((dvd_pow_self _ hp.out.ne_zero).trans (π.rootPB_pow_dvd 0))
  obtain ⟨n, hn⟩ := uniform_roots (Tame.action f) h₁ h₂ ξ hξ hperiod hgeom (Tame.swan_plus hs)
  apply Tame.completion_of_bound π w hw (N := n)
  intro b
  obtain ⟨c, hc⟩ := hn b
  exact ⟨c, hd.trans hc⟩

end ScottishTwenty.Vertical
end
