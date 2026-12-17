module

public import Mathlib.RingTheory.RingHom.Finite
public import TauCeti.RingTheory.AdicCompletion.Pi
public import TauCeti.RingTheory.Perfectoid.Integral.Map

/-!
# Problem 22 for integral perfectoid rings

A finite family in the tilt generates over the tilted base if and only if
its zeroth coordinates generate modulo `p`. The same coordinates can be
lifted arbitrarily in the untilt. This compares individual generating
families and gives the same finite generator bounds on both sides.
The Witt vector rings of the tilts have the very same bounds, detected
by Fontaine’s map.
-/

@[expose] public section

open TauCeti.Perfectoid Ideal

namespace LocalPerfectoid.ScottishBook
namespace Integral

variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

/-- The family `v` generates the target as a module via the specified ring homomorphism. -/
def Generates (f : A →+* B) (v : ι → B) : Prop :=
  letI := f.toAlgebra
  Submodule.span A (Set.range v) = ⊤

theorem finite_iff (f : A →+* B) :
    f.Finite ↔ ∃ (n : ℕ) (v : Fin n → B), Generates f v := by
  let := f.toAlgebra
  constructor
  · intro h
    have : Module.Finite A B := h
    exact Module.Finite.exists_fin (R := A) (M := B)
  · rintro ⟨n, v, hv⟩
    change Submodule.span A (Set.range v) = ⊤ at hv
    exact ⟨hv ▸ Submodule.fg_span (R := A) (Set.finite_range v)⟩

variable [Fintype ι]

/-- A complete Nakayama argument for a fixed family. The reduction maps
need only be surjective, compatible with the scalars, and have the indicated
kernel on the target. -/
theorem generates_iff_reduction {R S : Type*} [CommRing R] [CommRing S]
    (f : A →+* B) (g : R →+* S) (α : A →+* R) (β : B →+* S)
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hc : ∀ a, β (f a) = g (α a)) (I : Ideal A)
    [IsPrecomplete I A] [IsHausdorff (I.map f) B] (hk : RingHom.ker β = I.map f)
    (v : ι → B) : Generates f v ↔ Generates g (β ∘ v) := by
  let := f.toAlgebra
  let := g.toAlgebra
  have hlin (c : ι → A) : β (Fintype.linearCombination A v c) =
      Fintype.linearCombination R (β ∘ v) (α ∘ c) := by
    simp only [Fintype.linearCombination_apply, RingHom.smul_toAlgebra,
      map_sum, map_mul, hc, Function.comp_apply]
  unfold Generates
  rw [span_range_eq_top_iff_surjective_fintypeLinearCombination,
    span_range_eq_top_iff_surjective_fintypeLinearCombination]
  constructor
  · intro h s
    obtain ⟨y, rfl⟩ := hβ s
    obtain ⟨c, rfl⟩ := h y
    exact ⟨α ∘ c, (hlin c).symm⟩
  · intro h
    have : IsHausdorff I B := IsHausdorff.map_algebraMap_iff (S := B) |>.mp ‹_›
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨r, hr⟩ := h (β y)
    choose c hcr using fun i ↦ hα (r i)
    refine ⟨c, (Submodule.Quotient.eq _).mpr ?_⟩
    rw [Ideal.smul_top_eq_map, RingHom.algebraMap_toAlgebra, ← hk]
    change Fintype.linearCombination A v c - y ∈ RingHom.ker β
    rw [RingHom.mem_ker, map_sub, hlin, show α ∘ c = r from funext hcr, hr, sub_self]

variable (p : ℕ)

/-- A fixed list generates precisely when its reduction does. -/
theorem generates_iff_modP [IsPrecomplete (span {(p : A)}) A]
    [IsHausdorff (span {(p : B)}) B] (f : A →+* B) (v : ι → B) :
    Generates f v ↔ Generates (ModP.map p f) (Ideal.Quotient.mk (span {(p : B)}) ∘ v) := by
  have hmap : (span {(p : A)}).map f = span {(p : B)} := by
    rw [map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff ((span {(p : A)}).map f) B := hmap.symm ▸ ‹IsHausdorff _ B›
  exact generates_iff_reduction f (ModP.map p f) (Ideal.Quotient.mk (span {(p : A)}))
    (Ideal.Quotient.mk (span {(p : B)})) Ideal.Quotient.mk_surjective
    Ideal.Quotient.mk_surjective (fun a ↦ (ModP.map_mk p f a).symm) (span {(p : A)})
    (Ideal.mk_ker.trans hmap.symm) v

private theorem finite_iff_of_generates {R S : Type*} [CommRing R] [CommRing S]
    (f : A →+* B) (g : R →+* S) (β : B →+* S) (hβ : Function.Surjective β)
    (h : ∀ (n : ℕ) (v : Fin n → B), Generates f v ↔ Generates g (β ∘ v)) :
    f.Finite ↔ g.Finite := by
  rw [finite_iff, finite_iff]
  refine exists_congr fun n ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, (h n v).mp hv⟩
  · rintro ⟨w, hw⟩
    choose v hv using fun i ↦ hβ (w i)
    exact ⟨v, (h n v).mpr (by rwa [show β ∘ v = w from funext hv])⟩

/-- Module finiteness is detected modulo `p` for a precomplete source and a
separated target. This includes maps to the zero ring. -/
theorem finite_iff_modP [IsPrecomplete (span {(p : A)}) A]
    [IsHausdorff (span {(p : B)}) B] (f : A →+* B) :
    f.Finite ↔ (ModP.map p f).Finite :=
  finite_iff_of_generates f _ _ Ideal.Quotient.mk_surjective fun _ ↦ generates_iff_modP p f

section Witt

variable [Fact p.Prime] [CharP A p] [CharP B p] [PerfectRing A p] [PerfectRing B p]

/-- A finite family in the Witt vectors of a perfect ring generates if and
only if its constant terms do. -/
theorem generates_witt_iff (f : A →+* B) (v : ι → WittVector p B) :
    Generates (WittVector.map f) v ↔ Generates f (WittVector.constantCoeff ∘ v) := by
  have hmap : (span {(p : WittVector p A)}).map (WittVector.map f) =
      span {(p : WittVector p B)} := by
    rw [map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff ((span {(p : WittVector p A)}).map (WittVector.map f))
      (WittVector p B) := by
    rw [hmap]
    infer_instance
  exact generates_iff_reduction (WittVector.map f) f WittVector.constantCoeff
    WittVector.constantCoeff (WittVector.constantCoeff_surjective p)
    (WittVector.constantCoeff_surjective p) (fun a ↦ WittVector.map_coeff f a 0)
    (span {(p : WittVector p A)}) (WittVector.ker_constantCoeff.trans hmap.symm) v

/-- The Witt vector functor preserves and reflects finite maps of perfect
rings of characteristic `p`. -/
theorem finite_witt_iff (f : A →+* B) :
    (WittVector.map (p := p) f).Finite ↔ f.Finite :=
  finite_iff_of_generates _ f _ (WittVector.constantCoeff_surjective p) fun _ ↦
    generates_witt_iff p f

end Witt

variable [Fact p.Prime] [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B]
  [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]

/-- The zeroth Witt component of a generator of Fontaine's kernel
generates the kernel of reduction from the tilt. -/
theorem ker_coeff_zero {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) :
    RingHom.ker (PreTilt.coeff (O := A) (p := p) 0) = span {ξ.coeff 0} := by
  have h := IsIntegralPerfectoid.associated_untilt_coeff_zero hξ
  ext x
  rw [RingHom.mem_ker, ← PreTilt.mk_untilt_eq_coeff_zero,
    Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, mem_span_singleton,
    IsIntegralPerfectoid.dvd_iff_untilt_dvd h.dvd, h.dvd_iff_dvd_left]

/-- Over the tilt, the same test holds with the zeroth coefficients. -/
theorem generates_preTilt_iff (f : A →+* B) (v : ι → PreTilt B p) :
    Generates (PreTilt.map p f) v ↔ Generates (ModP.map p f) (PreTilt.coeff 0 ∘ v) := by
  obtain ⟨ξ, -, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have hη := WittVector.ker_fontaineTheta_eq_span_map f hξ
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero hξ
  have hT := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero hη
  have hmap : (span {ξ.coeff 0}).map (PreTilt.map p f) =
      span {(WittVector.map (PreTilt.map p f) ξ).coeff 0} := by
    rw [map_span, Set.image_singleton, WittVector.map_coeff]
  have : IsHausdorff ((span {ξ.coeff 0}).map (PreTilt.map p f)) (PreTilt B p) := by
    rw [hmap]
    infer_instance
  exact generates_iff_reduction (PreTilt.map p f) (ModP.map p f)
    (PreTilt.coeff 0) (PreTilt.coeff 0) (IsIntegralPerfectoid.coeff_surjective 0)
    (IsIntegralPerfectoid.coeff_surjective 0) (fun x ↦ PreTilt.coeff_map f x 0)
    (span {ξ.coeff 0}) ((ker_coeff_zero p hη).trans hmap.symm) v

/-- Any family in the untilt lifting the zeroth coefficients of a finite
family in the tilt generates if and only if the latter does. -/
theorem generates_iff_preTilt (f : A →+* B) (v : ι → B) (w : ι → PreTilt B p)
    (h : ∀ i, Ideal.Quotient.mk (span {(p : B)}) (v i) = PreTilt.coeff 0 (w i)) :
    Generates f v ↔ Generates (PreTilt.map p f) w := by
  rw [generates_iff_modP p, generates_preTilt_iff p]
  exact congrArg (Generates (ModP.map p f)) (funext h) |>.to_iff

/-- In particular a finite list generates over the tilted base if and only
if its sharps generate over the original base. -/
theorem generates_sharp_iff (f : A →+* B) (w : ι → PreTilt B p) :
    Generates f (fun i ↦ (w i).untilt) ↔ Generates (PreTilt.map p f) w :=
  generates_iff_preTilt p f _ w fun i ↦ PreTilt.mk_untilt_eq_coeff_zero (w i)

/-- Tilting preserves and reflects every finite bound on the number of
module generators, including the bound zero. -/
theorem exists_generates_iff_preTilt (f : A →+* B) (ι : Type*) [Fintype ι] :
    (∃ v : ι → B, Generates f v) ↔
      ∃ w : ι → PreTilt B p, Generates (PreTilt.map p f) w := by
  constructor
  · rintro ⟨v, hv⟩
    choose w hw using fun i ↦ IsIntegralPerfectoid.coeff_surjective (p := p) 0
      (Ideal.Quotient.mk (span {(p : B)}) (v i))
    exact ⟨w, (generates_iff_preTilt p f v w (fun i ↦ (hw i).symm)).mp hv⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (generates_sharp_iff p f w).mpr hw⟩

/-- Fontaine's map detects generating families for the induced map of
Witt vector rings of the tilts. -/
theorem generates_fontaineTheta_iff (f : A →+* B) (u : ι → WittVector p (PreTilt B p)) :
    Generates f (WittVector.fontaineTheta B p ∘ u) ↔
      Generates (WittVector.map (PreTilt.map p f)) u := by
  rw [generates_witt_iff]
  exact generates_iff_preTilt p f _ _ (fun i ↦ WittVector.mk_fontaineTheta (u i))

/-- The induced map of Fontaine rings is finite precisely when the original
map is finite. -/
theorem finite_iff_ainf (f : A →+* B) :
    f.Finite ↔ (WittVector.map (p := p) (PreTilt.map p f)).Finite :=
  (finite_iff_of_generates _ f _ IsIntegralPerfectoid.surjective_fontaineTheta fun _ u ↦
    (generates_fontaineTheta_iff p f u).symm).symm

end Integral

/-- Problem 22 for integral perfectoid rings. The nonunit assumptions are
required by the ring structure on Mathlib's `PreTilt` and hold automatically
for nonzero integral perfectoid rings. -/
theorem problem22_integral (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B]
    [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] (f : A →+* B) :
    f.Finite ↔ (PreTilt.map p f).Finite := by
  rw [Integral.finite_iff, Integral.finite_iff]
  exact exists_congr fun n ↦ Integral.exists_generates_iff_preTilt p f (Fin n)

/-- In the nonzero case, all instances needed by `PreTilt.map` follow
from integral perfectoidness and nontriviality of the target. -/
theorem problem22_integral_of_nontrivial (p : ℕ) [Fact p.Prime]
    {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B] (f : A →+* B) :
    letI := f.domain_nontrivial
    letI : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    letI : Fact ¬IsUnit (p : B) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    f.Finite ↔ (PreTilt.map p f).Finite := by
  let := f.domain_nontrivial
  have : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  have : Fact ¬IsUnit (p : B) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  exact problem22_integral p f

/-- For a zero target Mathlib does not put its usual ring structure on
`PreTilt`. The map on compatible sequences still exists and is surjective,
so in particular the induced map into the zero ring is finite. -/
theorem problem22_integral_zero (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    [Subsingleton B] (f : A →+* B) :
    f.Finite ∧ Subsingleton (PreTilt B p) ∧
      Function.Surjective (Perfection.mapMonoidHom p (ModP.map p f).toMonoidHom) := by
  have : Subsingleton (ModP B p) :=
    (Ideal.Quotient.mk_surjective (I := span {(p : B)})).subsingleton
  have h : Subsingleton (Perfection (ModP B p) p) := by
    unfold Perfection
    infer_instance
  exact ⟨.of_surjective f (Function.surjective_to_subsingleton f), h,
    Function.surjective_to_subsingleton _⟩

end LocalPerfectoid.ScottishBook
