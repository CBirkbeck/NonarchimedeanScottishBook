module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Noetherian.OfPrime
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Clearing denominators on a principal section of the uniform graph

A common denominator in a generic division calculation gives finite
generation, even if the ambient ring has not yet been proved noetherian.
For a double factor a single derivative detects the extra layer of the
prime. Cohen's theorem then allows the argument to be applied prime by prime.
-/

@[expose] public section
namespace ScottishThirty.Deformation
variable {R : Type*} [CommRing R]

theorem fg_of_scalar {I : Ideal R} {c : R} (hc : c ∈ I)
    (h : IsNoetherianRing (R ⧸ Ideal.span {c})) : I.FG := by
  let J := Ideal.span {c}
  have hJ : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc)
  apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
    (f := Ideal.Quotient.mk J) ((isNoetherianRing_iff_ideal_fg _).mp h _) _
    Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.mpr hJ]
  exact Submodule.fg_span_singleton c

/-- If a regular scalar sends an ideal inside one of its own principal
subideals, it suffices to know noetherianity modulo that scalar. -/
theorem fg_of_denominator {I : Ideal R} {c a : R} (hc : IsLeftRegular c)
    (h : IsNoetherianRing (R ⧸ Ideal.span {c})) (ha : a ∈ I)
    (hd : ∀ x ∈ I, a ∣ c * x) : I.FG := by
  let f : R →ₗ[R] R := LinearMap.mulLeft R c
  let g : R →ₗ[R] R := LinearMap.mulLeft R a
  let J : Ideal R := Submodule.comap g (Submodule.map f I)
  have hJ : c ∈ J := by
    change a * c ∈ Submodule.map f I
    exact ⟨a,ha,mul_comm c a⟩
  have he : Submodule.map f I = Submodule.map g J := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := hd x hx
      exact ⟨y, show g y ∈ Submodule.map f I from ⟨x,hx,hy⟩, hy.symm⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hy
  apply Submodule.fg_of_fg_map_injective f hc
  rw [he]
  exact Submodule.FG.map g (fg_of_scalar hJ h)

/-- Differentiation on an ideal becomes linear after reduction modulo
that ideal. Only the common kernel needs a division argument. -/
theorem fg_of_derivative (I : Ideal R) (h : IsNoetherianRing (R ⧸ I))
    (d : R →+ R) (hd : ∀ x y, d (x * y) = x * d y + y * d x)
    {J : Ideal R} (hJ : J.FG) (hj : ∀ x, x ∈ J ↔ x ∈ I ∧ d x ∈ I) : I.FG := by
  let q := Ideal.Quotient.mk I
  let f : I →ₗ[R] R ⧸ I :=
    { toFun := fun x ↦ q (d x)
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]
      map_smul' := fun r x ↦ by
        change q (d (r * x.val)) = q r * q (d x.val)
        rw [hd, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr x.property,
          zero_mul,add_zero] }
  have hk : f.ker.map I.subtype = J := by
    ext x
    rw [hj]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property, Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hy)⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx⟩, LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx'), rfl⟩
  have ht : (⊤ : Submodule R I).FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker f
    · let L := (⊤ : Submodule R I).map f
      let K : Ideal (R ⧸ I) :=
        { carrier := L
          zero_mem' := L.zero_mem
          add_mem' := L.add_mem
          smul_mem' := fun a _ hx ↦ by
            obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
            exact L.smul_mem r hx }
      exact Submodule.FG.restrictScalars_of_surjective (R := R)
        ((isNoetherianRing_iff_ideal_fg _).mp h K) Ideal.Quotient.mk_surjective
    · rw [top_inf_eq]
      apply Submodule.fg_of_fg_map_injective I.subtype Subtype.val_injective
      rw [hk]
      exact hJ
  change Submodule.FG I
  simpa using ht.map I.subtype

variable (S : Type*) [CommRing S] [Algebra S R]
  (hs : ∀ s : S, s ≠ 0 → IsNoetherianRing (R ⧸ Ideal.span {algebraMap S R s}))

include hs in
theorem fg_of_under {I : Ideal R} (hi : I.under S ≠ ⊥) : I.FG := by
  obtain ⟨s,h,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact fg_of_scalar h (hs s hne)

variable [Algebra.IsIntegral S R]

include hs in
theorem noetherian_mod_prime (I : Ideal R) [I.IsPrime] :
    IsNoetherianRing (R ⧸ I) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hle : I ≤ J.comap q := fun x hx ↦ show q x ∈ J from
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ J.zero_mem
  rcases hle.eq_or_lt with he|hlt
  · have he' : J.comap q = RingHom.ker q := he.symm.trans Ideal.mk_ker.symm
    have hz := (Ideal.map_eq_bot_iff_le_ker q).mpr he'.le
    rw [Ideal.map_comap_of_surjective q hq] at hz
    rw [hz]
    exact Submodule.fg_bot
  · have hu : I.under S < (J.comap q).under S := Ideal.IsIntegral.under_lt_under hlt
    have hj := (fg_of_under S hs (bot_le.trans_lt hu).ne').map q
    rwa [Ideal.map_comap_of_surjective q hq] at hj

include hs in
/-- In an integral extension it suffices to divide the kernel of one
derivative at each prime over zero, using one denominator for the whole
kernel. The zero derivative gives the case of an ordinary factor. -/
theorem noetherian_of_division
    (hr : ∀ s : S, s ≠ 0 → IsLeftRegular (algebraMap S R s))
    (hdiv : ∀ I : Ideal R, I.IsPrime → I.under S = ⊥ →
      ∃ (d : R →+ R) (s : S) (a : R), s ≠ 0 ∧ a ∈ I ∧ d a ∈ I ∧
        (∀ x y, d (x * y) = x * d y + y * d x) ∧
        ∀ x ∈ I, d x ∈ I → a ∣ algebraMap S R s * x) :
    IsNoetherianRing R := by
  apply IsNoetherianRing.of_prime
  intro I hi
  by_cases he : I.under S = ⊥
  · obtain ⟨d,s,a,hne,ha,hda,hd,hx⟩ := hdiv I hi he
    let J : Ideal R :=
      { carrier := {x | x ∈ I ∧ d x ∈ I}
        zero_mem' := ⟨I.zero_mem, (map_zero d).symm ▸ I.zero_mem⟩
        add_mem' := fun {x y} h k ↦
          ⟨I.add_mem h.1 k.1, (map_add d x y).symm ▸ I.add_mem h.2 k.2⟩
        smul_mem' := fun r x h ↦ by
          refine ⟨I.mul_mem_left r h.1, ?_⟩
          change d (r * x) ∈ I
          rw [hd]
          exact I.add_mem (I.mul_mem_left r h.2) (I.mul_mem_right _ h.1) }
    have hj : J.FG := fg_of_denominator (hr s hne) (hs s hne) ⟨ha,hda⟩
      (fun x h ↦ hx x h.1 h.2)
    exact fg_of_derivative I (noetherian_mod_prime S hs I) d hd hj (fun _ ↦ Iff.rfl)
  exact fg_of_under S hs he

end ScottishThirty.Deformation
