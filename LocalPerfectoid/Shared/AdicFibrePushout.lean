module

public import LocalPerfectoid.Shared.AdicFibreResidue
public import TauCeti.RingTheory.Huber.Perfect
public import TauCeti.RingTheory.Perfect.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect

/-!
# Inverse Frobenius on a completed pushout of Huber pairs

Suppose the base is perfect in characteristic p. It is enough for the
two maps into the pushout to factor continuously through perfect complete
Tate rings. The factorisations need not preserve any choice of plus ring.
The pushout property gives a continuous inverse to its Frobenius, without
uniformising or reducing the completed tensor product.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

section Roots

variable {p : ℕ} [Fact p.Prime]
  {R E : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
  [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
  {S : Pair R} {W : Pair E}

/-- A root of a morphism of Huber pairs. -/
def HasRoot (p : ℕ) (f : Pair.Hom S W) : Prop :=
  ∃ a : Pair.Hom S W, ∀ x, (a.toRingHom x) ^ p = f.toRingHom x

theorem hasRoot_of_factor (p : ℕ) [Fact p.Prime] (f : Pair.Hom S W)
    {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [T2Space D] [CompleteSpace D]
    [CharP D p] [PerfectRing D p] (j : R →+* D) (hj : Continuous j)
    (k : D →+* E) (hk : Continuous k) (hkj : k.comp j = f.toRingHom) :
    HasRoot p f := by
  let r := (frobeniusEquiv D p).symm.toRingHom
  have hr : Continuous r :=
    (frobeniusEquiv D p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p)
  let a := k.comp (r.comp j)
  have ha (x : R) : (a x) ^ p = f.toRingHom x := by
    change k (r (j x)) ^ p = _
    rw [← map_pow, ← hkj]
    exact congrArg k ((frobeniusEquiv D p).apply_symm_apply (j x))
  refine ⟨⟨a, hk.comp (hr.comp hj), ?_⟩, ha⟩
  intro x hx
  exact W.isRingOfIntegralElements.mem_of_pow_mem (Fact.out : p.Prime).pos
    (by rw [ha]; exact f.map_mem_plus x hx)

end Roots

section Pushout

variable {R S H E : Type}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsHuberRing S]
  [CommRing H] [TopologicalSpace H] [IsTopologicalRing H] [IsHuberRing H]
  [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [IsHuberRing E] [CompleteSpace E] [T2Space E]
  {P : Pair R} {Q : Pair S} {U : Pair H} {W : Pair E}
  {f : Pair.Hom P Q} {g : Pair.Hom P U} {i : Pair.Hom Q W} {j : Pair.Hom U W}

/-- A completed pushout with roots on both structural maps over a perfect base is perfect. -/
theorem perfect_pushout {p : ℕ} [Fact p.Prime] [PerfectRing R p] [CharP R p]
    (h : IsCompletedPushout f g i j) (hi : HasRoot p i) (hj : HasRoot p j) :
    PerfectRing E p := by
  rcases subsingleton_or_nontrivial E with he|he
  · exact ⟨Function.bijective_of_subsingleton _⟩
  have := charP_of_map p (i.comp f).toRingHom
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  have hab : a.comp f = b.comp g := by
    apply Pair.Hom.ext
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := surjective_frobenius R p x
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
    change a.toRingHom (f.toRingHom (y ^ p)) = b.toRingHom (g.toRingHom (y ^ p))
    rw [map_pow, map_pow, map_pow, map_pow, ha, hb]
    simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply] using
      DFunLike.congr_fun (congrArg Pair.Hom.toRingHom h.condition) y
  obtain ⟨k,⟨hki,hkj⟩,_⟩ := h.existsUnique_desc E W a b hab
  let φ : Pair.Hom W W :=
    ⟨frobenius E p, continuous_pow p, fun x hx => W.plus.pow_mem hx p⟩
  have heq : φ.comp k = Pair.Hom.id W := by
    apply h.hom_ext
    · rw [Pair.Hom.comp_assoc, hki, Pair.Hom.id_comp]
      apply Pair.Hom.ext
      rw [Pair.Hom.toRingHom_comp]
      exact RingHom.ext ha
    · rw [Pair.Hom.comp_assoc, hkj, Pair.Hom.id_comp]
      apply Pair.Hom.ext
      rw [Pair.Hom.toRingHom_comp]
      exact RingHom.ext hb
  have hpow (x : E) : (k.toRingHom x) ^ p = x :=
    by simpa only [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.comp_apply,
      RingHom.id_apply, φ, frobenius_def] using DFunLike.congr_fun (congrArg Pair.Hom.toRingHom heq) x
  refine ⟨?_, fun x => ⟨_,hpow x⟩⟩
  intro x y hxy
  change x ^ p = y ^ p at hxy
  simpa only [map_pow, hpow] using congrArg k.toRingHom hxy

end Pushout

section Origin

variable {H : Type} [Field H] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  [Valued H Γ] [IsTateRing H]
  {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsHuberRing E] [T2Space E] [Nontrivial E]

/-- Factor a map through a valued embedding once its generators land in the image. -/
theorem factor_valued {R : Type} [CommRing R] [TopologicalSpace R]
    (f : R →+* E) (hf : Continuous f) (j : H →+* E) (hj : Continuous j)
    (h : ∀ x, f x ∈ j.range) :
    ∃ k : R →+* H, Continuous k ∧ j.comp k = f := by
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨RingHom.injective_codRestrict.mpr j.injective, j.rangeRestrict_surjective⟩
  let k := e.symm.toRingHom.comp (f.codRestrict j.range h)
  have he (x : R) : j (k x) = f x :=
    congrArg Subtype.val (e.apply_symm_apply (f.codRestrict j.range h x))
  refine ⟨k, (valued_inducing j hj).continuous_iff.mpr ?_, RingHom.ext he⟩
  rwa [show (j ∘ k) = f from funext he]

end Origin

end
end LocalPerfectoid.Fibres
