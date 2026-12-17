module
public import LocalPerfectoid.Questions.Q39.ThickComparison
public import LocalPerfectoid.Questions.Q39.AlgebraicStep

/-! # Evaluation of alternating chart sections on the model fibres

Denominators are cancelled only in the actual local rings, before
reduction. The product denominator divided by a power of the first
entry is a unit on the entire intersection.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre.Tuple

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.Huber Inverse
open scoped Classical

variable {B : Type} [CommRing B] {R : Subring B} {π : R} {i j : Model π}
  {α β : Type} {f : α → R} {h : β → R} (hf : ideal f = i.I) {k : ℕ}

def gen (a : α) : i.I :=
  ⟨f a, hf ▸ (show f a ∈ ideal f from Ideal.subset_span ⟨a, rfl⟩)⟩

def U (a : α) : Opens (Fibre i) := chartOpen (gen hf a) 1

abbrev V (t : Fin (k + 1) → α) : Opens (Fibre i) :=
  ∏ᶜ fun j ↦ U hf (t j)

theorem mem {x : Fibre i} {t : Fin (k + 1) → α} :
    x ∈ V hf t ↔ ∀ a, (x.coord (gen hf (t a))).isSome := by
  constructor
  · exact fun hx a ↦ (mem_principal_one ..).mp
      ((Pi.π (fun j ↦ U hf (t j)) a).le hx)
  intro hx
  have hle : (⨅ j, U hf (t j)) ≤ V hf t :=
    (Pi.lift (fun j ↦ homOfLE (iInf_le (fun j ↦ U hf (t j)) j))).le
  apply hle
  change x ∈ (((⨅ j, U hf (t j)) : Opens (Fibre i)) : Set (Fibre i))
  rw [Opens.coe_iInf, Set.mem_iInter]
  exact fun a ↦ (mem_principal_one ..).mpr (hx a)

variable (t : Fin (k + 1) → α)

theorem den_regular (x : V hf t) : IsRegular (x.val.scalar (den f t)) := by
  rw [den, map_prod]
  exact IsRegular.prod (fun a _ ↦ active_regular ((mem hf).mp x.property a))

def first : i.I := gen hf (t 0)

theorem first_active (x : V hf t) : (x.val.coord (first hf t)).isSome :=
  (mem hf).mp x.property 0

theorem fraction_den :
    ∃ r : C (first hf t), algebraMap R (C (first hf t)) (first hf t).val ^ (k + 1) * r =
      algebraMap R (C (first hf t)) (den f t) ∧
      ∀ x : V hf t, x.val ∈ principal (first hf t) r := by
  let d := first hf t
  choose z hz using fun a ↦ divides d.property (gen hf (t a)).property
  refine ⟨∏ a, z a, ?_, ?_⟩
  · change algebraMap R (C d) d.val ^ (k + 1) * ∏ a, z a =
      algebraMap R (C d) (∏ a, (gen hf (t a)).val)
    rw [map_prod]
    simp_rw [hz]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  intro x
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (first_active hf t x)
  refine ⟨p, hp, fun h ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp h
  exact ratio_out hp ((mem hf).mp x.property a) (hz a).symm ha

theorem den_divides (x : V hf t) {a : R} (ha : a ∈ ideal f ^ (k + 1)) :
    x.val.scalar (den f t) ∣ x.val.scalar a := by
  obtain ⟨r, hr, hu⟩ := fraction_den hf t
  let d := first hf t
  let e := eval (first_active hf t x)
  rw [hf] at ha
  obtain ⟨z, hz⟩ := (show ∃ z : C d, algebraMap R (C d) d.val ^ (k + 1) * z =
    algebraMap R (C d) a from (i.chart d).fraction_exists ha)
  have h₁ := congrArg e hr
  have h₂ := congrArg e hz
  unfold e at *
  rw [map_mul, map_pow, eval_base, eval_base] at h₁ h₂
  rw [← h₁, ← h₂]
  exact mul_dvd_mul dvd_rfl (unit_eval (hu x)).dvd

def atPoint (x : V hf t) : chart f t →+* At x.val :=
  letI := x.val.scalar.toAlgebra
  (Ideal.affineBlowupLift (ideal f ^ (k + 1)) (den f t) (Loc f t) (B := At x.val)
    (Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ Ideal.mem_span_singleton.mpr
      (den_divides hf t x ha)) (den_regular hf t x).left).toRingHom

theorem atPoint_base (x : V hf t) (a : R) :
    atPoint hf t x (algebraMap R (chart f t) a) = x.val.scalar a := by
  let := x.val.scalar.toAlgebra
  exact (Ideal.affineBlowupLift (ideal f ^ (k + 1)) (den f t) (Loc f t) (B := At x.val)
    (Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ Ideal.mem_span_singleton.mpr
      (den_divides hf t x ha)) (den_regular hf t x).left).commutes a

variable (n : ℕ)

def reducedPoint (x : V hf t) : Thick.reduced f π n t →+* Residue n x.val :=
  Ideal.quotientMap (Ideal.span {x.val.scalar π ^ n}) (atPoint hf t x)
    (I := Ideal.span {algebraMap R (chart f t) π ^ n}) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, atPoint_base]
    exact Ideal.subset_span (Set.mem_singleton _))

theorem reducedPoint_reduce (x : V hf t) (z : chart f t) :
    reducedPoint hf t n x (Thick.reduce f π n t z) = quotient n x.val (atPoint hf t x z) := rfl

/-- One fraction on the first affine chart suffices over the intersection. -/
theorem isFraction (z : Thick.reduced f π n t) :
    IsFraction n (fun x : V hf t ↦ reducedPoint hf t n x z) (first hf t) := by
  obtain ⟨z, rfl⟩ := Thick.reduce_surj f π n t z
  obtain ⟨m, a, ha, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup (den_mem f t) z
  obtain ⟨r, hr, hu⟩ := fraction_den hf t
  let d := first hf t
  rw [hf, ← pow_mul] at ha
  obtain ⟨w, hw⟩ := (show ∃ z : C d, algebraMap R (C d) d.val ^ ((k + 1) * m) * z =
    algebraMap R (C d) a from (i.chart d).fraction_exists ha)
  refine ⟨w, r ^ m, fun x ↦ ?_⟩
  obtain ⟨p, hp, hp'⟩ := hu x
  have hm : x.val ∈ principal d (r ^ m) :=
    ⟨p, hp, fun h ↦ hp' (p.isPrime.mem_of_pow_mem m h)⟩
  refine ⟨hm, ?_⟩
  have h₁ := congrArg (eval (active hm)) hr
  have h₂ := congrArg (eval (active hm)) hw
  have h₃ := congrArg (atPoint hf t x) he
  rw [map_mul, map_pow, eval_base, eval_base] at h₁ h₂
  rw [map_mul, map_pow, atPoint_base, atPoint_base] at h₃
  have eq : eval (active hm) (r ^ m) * atPoint hf t x z = eval (active hm) w := by
    apply ((active_regular (active hm)).pow ((k + 1) * m)).left
    change x.val.scalar d.val ^ ((k + 1) * m) * _ = x.val.scalar d.val ^ ((k + 1) * m) * _
    rw [h₂, ← mul_assoc, pow_mul, map_pow, ← mul_pow, h₁, h₃]
  have eq' := congrArg (quotient n x.val) eq
  rw [map_mul] at eq'
  exact eq'

def component : Thick.reduced f π n t →+* sections n (V hf t) where
  toFun z := ⟨fun x ↦ reducedPoint hf t n x z,
    fun x ↦ ⟨V hf t, x.property, 𝟙 _, first hf t, isFraction hf t n z⟩⟩
  map_zero' := Subtype.ext (funext fun x ↦ map_zero (reducedPoint hf t n x))
  map_one' := Subtype.ext (funext fun x ↦ map_one (reducedPoint hf t n x))
  map_add' z w := Subtype.ext (funext fun x ↦ map_add (reducedPoint hf t n x) z w)
  map_mul' z w := Subtype.ext (funext fun x ↦ map_mul (reducedPoint hf t n x) z w)

theorem component_apply (z : chart f t) (x : V hf t) :
    (component hf t n (Thick.reduce f π n t z)).val x =
      quotient n x.val (atPoint hf t x z) := rfl

/-- Compatibility with an ambient localization map. The only regularity
needed is that the source denominator remains regular at the target. -/
theorem atPoint_natural (x : V hf t) {l : ℕ} (hg : ideal h = j.I)
    (v : Fin (l + 1) → β) (y : V hg v) (ρ : At x.val →+* At y.val)
    (hρ : ∀ a, ρ (x.val.scalar a) = y.val.scalar a)
    (hr : IsRegular (y.val.scalar (den f t))) (φ : Loc f t →+* Loc h v)
    (hφ : ∀ a, φ (algebraMap R (Loc f t) a) = algebraMap R (Loc h v) a)
    (z : chart f t) (w : chart h v) (hw : w.val = φ z.val) :
    ρ (atPoint hf t x z) = atPoint hg v y w := by
  obtain ⟨m, a, _, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup (den_mem f t) z
  have hz : algebraMap R (Loc f t) (den f t) ^ m * z.val = algebraMap R (Loc f t) a :=
    congrArg Subtype.val he
  have h₁ := congrArg φ hz
  rw [map_mul, map_pow, hφ, hφ, ← hw] at h₁
  have he' : algebraMap R (chart h v) (den f t) ^ m * w = algebraMap R (chart h v) a :=
    Subtype.ext h₁
  have h₂ := congrArg (atPoint hf t x) he
  have h₃ := congrArg (atPoint hg v y) he'
  rw [map_mul, map_pow, atPoint_base, atPoint_base] at h₂ h₃
  have h₄ := congrArg ρ h₂
  rw [map_mul, map_pow, hρ, hρ] at h₄
  exact (hr.pow m).left (h₄.trans h₃.symm)

theorem component_face (s : Fin (k + 2) → α) (a : Fin (k + 2))
    (z : chart f (s ∘ a.succAbove)) :
    component hf s n (Thick.reduce f π n s
      ⟨face f s a z.val, face_regular f s a z.property⟩) =
      restrict n (Pi.lift fun j ↦ Pi.π (fun l ↦ U hf (s l)) (a.succAbove j))
        (component hf (s ∘ a.succAbove) n (Thick.reduce f π n _ z)) := by
  apply Subtype.ext
  funext x
  let t := s ∘ a.succAbove
  let y : V hf t := ⟨x.val, (mem hf).mpr (fun j ↦ (mem hf).mp x.property (a.succAbove j))⟩
  exact congrArg (quotient n x.val) (atPoint_natural hf t y hf s x
    (RingHom.id _) (fun _ ↦ rfl) (den_regular hf t y) (face f s a) (face_map f s a)
    z ⟨_, face_regular f s a z.property⟩ rfl).symm

def ComponentsBijective : Prop :=
  ∀ {k : ℕ} (t : Fin (k + 1) → α), Function.Bijective (component hf t n)

def iso (hb : ComponentsBijective hf n) :
    Thick.SectionsIso (X := TopCat.of (Fibre i)) f π n (U hf) (additiveSheaf n i) where
  component t := AddEquiv.ofBijective (component hf t n).toAddMonoidHom (hb t)
  face := fun s a z ↦ component_face hf n s a z

theorem iso_apply (hb : ComponentsBijective hf n) (z : Thick.reduced f π n t) :
    (iso hf n hb).component t z = component hf t n z := rfl

theorem component_constant (r : R) :
    component hf t n (Thick.reduce f π n t (algebraMap R (chart f t) r)) =
      constant n r (V hf t) := by
  apply Subtype.ext
  funext x
  rw [component_apply, atPoint_base]
  rfl

theorem component_smul (r : R) (x : Thick.reduced f π n t) :
    constant n r (V hf t) * component hf t n x = component hf t n (r • x) := by
  rw [Algebra.smul_def, map_mul, ← component_constant hf t n, (Thick.reduce f π n t).commutes]

theorem iso_smul [Finite α] [LinearOrder α] (hb : ComponentsBijective hf n)
    (hU : ⨆ a, U hf a = ⊤) (hF : Leray.acyclic (X := TopCat.of (Fibre i)) (U hf)
      (additiveSheaf n i))
    (q : ℕ) (r : R) (z : Thick.H f π n q) :
    (iso hf n hb).sheafEquiv hU hF q (r • z) =
      Sheaf.H.map (multiply n i r) q ((iso hf n hb).sheafEquiv hU hF q z) :=
  (iso hf n hb).sheafEquiv_smul hU hF q r (multiply n i r)
    (fun t x ↦ component_smul hf t n r x) z

theorem iso_constant [Finite α] [LinearOrder α] (hb : ComponentsBijective hf n)
    (hU : ⨆ a, U hf a = ⊤) (hF : Leray.acyclic (X := TopCat.of (Fibre i)) (U hf)
      (additiveSheaf n i))
    (r : R) :
    (iso hf n hb).sheafEquiv hU hF 0 (Thick.constant f π n r) = constantClass n i r := by
  refine (iso hf n hb).sheafEquiv_constant hU hF r _ (fun t ↦ ?_)
  erw [constantClass, (Sheaf.H.equiv₀ (additiveSheaf n i) isTerminalTop).apply_symm_apply]
  exact (component_constant hf t n r).symm

variable [TopologicalSpace B] [IsTopologicalRing B]
  (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B))

variable (hg : ideal (combine f h) = j.I) (e : j ≤ i)

theorem projection (a : α × β) :
    U hg a ≤ (Opens.map (step hπ ho e)).obj (U hf a.1) := by
  intro y hy
  change transition hπ ho e y ∈ principal (gen hf a.1) 1
  obtain ⟨x, rfl⟩ := surjective_center hπ ho _ y
  rw [transition_center, mem_principal_one, active_center]
  have ha := (active_center hπ j x (gen hg a)).mp ((mem_principal_one ..).mp hy)
  change x ∈ domain j.I (f a.1 * h a.2) at ha
  rw [← hg, show ideal (combine f h) = ideal f * ideal h from span_combine f h,
    hf, domain_mul (show f a.1 ∈ i.I from (gen hf a.1).property)
    (show h a.2 ∈ ideal h from Ideal.subset_span ⟨a.2, rfl⟩)] at ha
  exact ha.1

variable [IsTateRing B]

theorem compatible (hb : ComponentsBijective hf n) (hc : ComponentsBijective hg n) (q : ℕ) :
    (iso hf n hb).compatible (iso hg n hc) (step hπ ho e) (restrictMap n hπ ho e)
      (projection hf hπ ho hg e) q := by
  intro v z w hw
  let t := Prod.fst ∘ v
  let p := step hπ ho e
  let s := component hf t n (Thick.reduce f π n t z)
  let r := component hg v n (Thick.reduce (combine f h) π n v w)
  let l : V hg v ⟶ (Opens.map p).obj (V hf t) := homOfLE (by
    intro y hy
    change transition hπ ho e y ∈ V hf t
    exact (mem hf).mpr (fun a ↦ active (projection hf hπ ho hg e (v a)
      ((Pi.π (fun b ↦ U hg (v b)) a).le hy))))
  change restrict n l ((restrictMap n hπ ho e).hom.app (op (V hf t)) s) = r
  refine (congrArg (restrict n l) (coefficients_section hπ ho n e (V hf t) s)).trans ?_
  apply Subtype.ext
  funext y
  let x : V hf t := ⟨transition hπ ho e y.val, l.le y.property⟩
  have hr : IsRegular (y.val.scalar (den f t)) := by
    have hh := den_regular hg v y
    rw [den_product, map_mul] at hh
    exact hh.of_mul_left
  exact congrArg (quotient n y.val) (atPoint_natural hf t x hg v y
    (transitionAt hπ ho e y.val) (transitionAt_scalar hπ ho e y.val) hr
    (project f h v) (project_map f h v) z w hw)

theorem iso_restrict [Finite α] [Finite β] [LinearOrder α] [LinearOrder (α × β)]
    (hb : ComponentsBijective hf n) (hc : ComponentsBijective hg n)
    (hU : ⨆ a, U hf a = ⊤) (hW : ⨆ a, U hg a = ⊤)
    (hF : Leray.acyclic (X := TopCat.of (Fibre i)) (U hf) (additiveSheaf n i))
    (hG : Leray.acyclic (X := TopCat.of (Fibre j)) (U hg) (additiveSheaf n j))
    (q : ℕ) (z : Thick.H f π n q) :
    (iso hg n hc).sheafEquiv hW hG q (Thick.pullClasses f h π n q z) =
      whole (step hπ ho e) (restrictMap n hπ ho e) q ((iso hf n hb).sheafEquiv hU hF q z) :=
  (iso hf n hb).sheafEquiv_restrict (iso hg n hc) (step hπ ho e) (restrictMap n hπ ho e)
    (projection hf hπ ho hg e) hU hW hF hG q (compatible hf n hπ ho hg e hb hc q) z

end ScottishThirtyNine.Charts.Center.Fibre.Tuple
end
