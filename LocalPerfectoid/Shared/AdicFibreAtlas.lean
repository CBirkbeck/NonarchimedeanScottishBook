module
public import TauCeti.RingTheory.Perfect.Basic
public import LocalPerfectoid.Shared.AdicFibreResidue
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.IsSheafFor

/-!
# A perfectoid atlas forces perfect global sections in characteristic p

We allow arbitrary open charts with a priori varying primes.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Sparse CategoryTheory TopologicalSpace Opposite
set_option maxHeartbeats 1500000

section Glue

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {Aplus : Subring A}

theorem perfect_glue (P : PairOfDefinition A) (p : ℕ)
    (h : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus))
    (W : Opens ↥(spa Aplus)) {ι : Type} (U : ι → Opens ↥(spa Aplus))
    (hUW : ∀ i, U i ≤ W) (hc : ∀ x ∈ W, ∃ i, x ∈ U i)
    (hU : ∀ i, PerfectRing (presentationLimit (P := P) Aplus (U i)) p)
    (hij : ∀ i j, PerfectRing (presentationLimit (P := P) Aplus (U i ⊓ U j)) p) :
    PerfectRing (presentationLimit (P := P) Aplus W) p := by
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
  have hS := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _root_.TopCommRingCat) hO)
  have hglue := (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P hUW).mp
    (hS.isSheafFor _ (by
      intro x hx
      obtain ⟨i, hi⟩ := hc x hx
      exact ⟨_, homOfLE (hUW i), Sieve.ofArrows_mk _ _ i, hi⟩))
  let r := fun i ↦ (presentationLimitMap (P := P) (hUW i)).hom.val
  constructor
  constructor
  · intro x y hxy
    change x ^ p = y ^ p at hxy
    refine (hglue (fun i => r i x) (by
      intro i j
      simp only [r,presentationLimitMap_apply_presentationLimitMap_apply])).unique
      (fun _ => rfl) (fun i => ?_)
    apply (hU i).bijective_frobenius.injective
    change r i y ^ p = r i x ^ p
    rw [← map_pow, ← map_pow, hxy]
  intro Z
  let Z' := fun i ↦ (presentationLimitMap (P := P) (hUW i)).hom.val Z
  have hcomp : ∀ i j, (presentationLimitMap (P := P) (inf_le_left : U i ⊓ U j ≤ U i)).hom.val
      (Z' i) = (presentationLimitMap (P := P) (inf_le_right : U i ⊓ U j ≤ U j)).hom.val
      (Z' j) := by
    intro i j
    simp only [Z', presentationLimitMap_apply_presentationLimitMap_apply]
  have hr (i : ι) : ∃ y : presentationLimit (P := P) Aplus (U i), y ^ p = Z' i :=
    (hU i).bijective_frobenius.surjective (Z' i)
  choose r hr using hr
  obtain ⟨y, hy, _⟩ := hglue r (by
    intro i j
    apply (hij i j).bijective_frobenius.injective
    change ((presentationLimitMap (P := P) (inf_le_left : U i ⊓ U j ≤ U i)).hom.val (r i)) ^ p =
      ((presentationLimitMap (P := P) (inf_le_right : U i ⊓ U j ≤ U j)).hom.val (r j)) ^ p
    rw [← map_pow, ← map_pow, hr, hr, hcomp])
  have hyZ : y ^ p = Z := (hglue Z' hcomp).unique (fun i ↦ by rw [map_pow, hy, hr])
    (fun _ ↦ rfl)
  exact ⟨y,hyZ⟩

end Glue

/-- The rings of sections over every open are perfect. -/
def PerfectSections (p : ℕ) (X : PreAdicSpace.{0}) :=
  ∀ U : Opens X, PerfectRing (X.toPresheafedSpace.presheaf.obj (op U)).obj p

theorem perfect_sections_of_iso {X Y : PreAdicSpace.{0}} {p : ℕ} (e : X ≅ Y)
    (hY : PerfectSections p Y) : PerfectSections p X := by
  intro U
  let f := (PreAdicSpace.forgetToPresheafedSpace.mapIso e).inv
  let a := asIso (f.c.app (op U))
  have ht : PerfectRing _ p := hY ((Opens.map f.base).obj U)
  refine @MulEquiv.perfectRing _ _ _ _ (RingEquiv.ofRingHom a.inv.hom.val a.hom.hom.val
    (RingHom.ext a.hom_inv_id_apply) (RingHom.ext a.inv_hom_id_apply)).toMulEquiv p ?_
  exact ht

theorem perfect_sections_of_restrict {X : PreAdicSpace.{0}} {p : ℕ}
    (U : Opens X) (h : PerfectSections p (X.restrict U.isOpenEmbedding))
    (V : Opens X) (hv : V ≤ U) :
    PerfectRing (X.toPresheafedSpace.presheaf.obj (op V)).obj p := by
  let V' := (Opens.map U.inclusion').obj V
  have he : U.isOpenEmbedding.functor.obj V' = V := by
    apply SetLike.coe_injective
    change U.inclusion' '' (U.inclusion' ⁻¹' (V : Set X)) = _
    exact Set.image_preimage_eq_of_subset (by rw [Opens.set_range_inclusion']; exact hv)
  rw [← he]
  exact h V'

section Chart
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

theorem perfect_sections_of_perfect (p : ℕ) [Fact p.Prime] [PerfectRing A p]
    (hp0 : (p : A) = 0) (P : PairOfDefinition A) (S : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) :
    PerfectSections p (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP) := by
  intro W
  change PerfectRing ((presentationLimitPresheaf P S.plus).obj (op W)).obj p
  rw [presentationLimitPresheaf_obj]
  let V : Opens ↥(spa S.plus) := W
  let U := fun i : PresentationIndex (P := P) S.plus V ↦ spaBasicOpen S.plus i.pres.num i.pres.den
  have hU (i) : U i ∈ spaRationalOpens S.plus := spaBasicOpen_mem_spaRationalOpens i.isOpen_span
  have hr := fun {U} (h : U ∈ spaRationalOpens S.plus) =>
    perfectRing_presentationLimit_of_mem_spaRationalOpens P hp0
      S.isRingOfIntegralElements.isPowerBounded_of_mem h
  exact perfect_glue P p (isSheaf_presentationLimitPresheaf_of_isSheafyRing P
    S.isRingOfIntegralElements hP (isSheafyRing_of_perfectRing hp0)) V U
    (fun i => i.le_open) (fun _ hx => exists_presentationIndex_mem (P := P) hx)
    (fun i => hr (hU i)) (fun i j => hr (inf_mem_spaRationalOpens (hU i) (hU j)))

end Chart

/-- An affinoid perfectoid model, using an arbitrary ring of integral elements,
and an isomorphism of pre-adic spaces including their presheaf and valuations. -/
def PerfectoidModel (X : PreAdicSpace.{0}) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus),
    (∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q B) ∧
    Nonempty (X ≅ presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)

/-- Every point belongs to an open admitting an affinoid perfectoid model. -/
def PerfectoidAtlas (X : PreAdicSpace.{0}) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ PerfectoidModel (X.restrict U.isOpenEmbedding)

theorem PerfectoidAtlas.of_iso {X Y : PreAdicSpace.{0}} (e : X ≅ Y)
    (h : PerfectoidAtlas X) : PerfectoidAtlas Y := by
  intro y
  obtain ⟨U, hy, B, br, bu, ba, bi, bt, bc, bs, S, P, hP, hB, ⟨k⟩⟩ := h (e.inv.base y)
  exact ⟨(Opens.map e.inv.base).obj U, Opens.mem_map.mpr hy, B, br, bu, ba, bi, bt, bc, bs,
    S, P, hP, hB, ⟨(PreAdicSpace.restrictIso e U).symm ≪≫ k⟩⟩

abbrev sections (X : PreAdicSpace.{0}) :=
  (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj

section Global

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

def sectionsEquiv (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) :
    sections (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP) ≃+* A := by
  let e' := presentationLimitPreAdicSpaceTopIso P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP
  exact RingEquiv.ofRingHom e'.hom.val e'.inv.val
    (RingHom.ext e'.inv_hom_id_apply) (RingHom.ext e'.hom_inv_id_apply)

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A] in
theorem perfect_sections_of_model {p : ℕ} [Fact p.Prime] [CharP A p]
    (X : PreAdicSpace.{0}) (f : A →+* sections X) (h : PerfectoidModel X) :
    PerfectSections p X := by
  obtain ⟨B,_,_,_,_,_,_,_,S,P,hP,⟨q,hq,hperf⟩,⟨e⟩⟩ := h
  let ψ := (sectionsEquiv S P hP).toRingHom.comp (e.inv.appTop.comp f)
  have hp0 : (p : B) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg ψ (CharP.cast_eq_zero A p)
  have hpB : PerfectRing B p := by
    rcases subsingleton_or_nontrivial B with hB|hB
    · exact ⟨Function.bijective_of_subsingleton _⟩
    have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
    have hqp := perfectoid_prime_eq B p hq
    subst q
    exact isPerfectoidTateRing_iff_perfectRing.mp hperf
  exact perfect_sections_of_iso e (perfect_sections_of_perfect p hp0 P S hP)


theorem perfect_of_atlas_presentation (p : ℕ) [Fact p.Prime] [CharP A p]
    (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (hs : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (h : PerfectoidAtlas (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)) : PerfectRing A p := by
  let X := presentationLimitPreAdicSpace P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP
  let e := sectionsEquiv S P hP
  choose U hU hmodels using h
  have hr (x : X) (V : Opens X) (hv : V ≤ U x) :
      PerfectRing (presentationLimit (P := P) S.plus V) p := by
    have h₀ := perfect_sections_of_model (p := p) _
      ((X.ofRestrict (U x).isOpenEmbedding).appTop.comp e.symm.toRingHom) (hmodels x)
    have h₁ := perfect_sections_of_restrict (U x) h₀ V hv
    change PerfectRing ((presentationLimitPresheaf P S.plus).obj (op V)).obj p at h₁
    rw [presentationLimitPresheaf_obj] at h₁
    exact h₁
  have hglobal := perfect_glue P p hs ⊤ U (fun _ => le_top)
    (fun x _ => ⟨x,hU x⟩) (fun x => hr x _ le_rfl) (fun x y => hr x _ inf_le_left)
  refine @MulEquiv.perfectRing _ _ _ _ e.toMulEquiv p ?_
  change PerfectRing ((presentationLimitPresheaf P S.plus).obj (op ⊤)).obj p
  rw [presentationLimitPresheaf_obj]
  exact hglobal

/-- Perfectoidness descends from an arbitrary open perfectoid atlas on a
sheafy complete Hausdorff Tate pair in characteristic p. -/
theorem perfect_of_atlas (p : ℕ) [Fact p.Prime] [CharP A p]
    (S : Pair A) (hs : IsSheafyForEveryPresentation S.plus)
    (h : PerfectoidAtlas (ofPair S hs).obj) : PerfectRing A p := by
  obtain ⟨P,hP,hsh⟩ := hs.exists_compatible_isSheaf
  let e := PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation S hs P hP)
  exact perfect_of_atlas_presentation p S P hP hsh (h.of_iso e)

end Global

end
end LocalPerfectoid.Fibres
