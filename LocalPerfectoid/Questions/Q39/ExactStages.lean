module

public import LocalPerfectoid.Questions.Q39.Inverse
public import LocalPerfectoid.Questions.Q39.Pullback

/-! # Integral transfer along inverse systems of topological spaces

The maps of sheaves on different spaces are given in direct-image form.
The transition maps on quotient sheaves are induced by the cokernel.
In particular the hypotheses of the comparison theorem involve no
choices of maps of long exact sequences.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Inverse

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.CategoryTheory

universe u v

variable {X Y Z : TopCat.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  {F : Ab X} {G : Ab Y} {H : Ab Z}
  (a : F ⟶ (push f).obj G) (b : G ⟶ (push g).obj H)

abbrev constantMap := ((Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
  (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  (AddCommGrpCat.of (ULift.{u} ℤ))).inv

/-- Global cohomology with a simultaneous change of space and coefficients. -/
def whole (n : ℕ) : F.H n →+ G.H n :=
  Transfer.pull (pb f) (constantMap f) (mate f a) n

theorem whole_top (n : ℕ) (z : F.H' n ⊤) :
    whole f a n ((F.cohomologyPresheafObjIsoH n isTerminalTop).hom z) =
      (G.cohomologyPresheafObjIsoH n isTerminalTop).hom
        (pull f a n (U := ⊤) (V := ⊤) le_rfl z) :=
  (pull_top f a n z).symm

theorem whole_id (F : Ab X) (n : ℕ) (z : F.H n) :
    whole (𝟙 X) (G := F) (𝟙 F) n z = z := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (F.cohomologyPresheafObjIsoH n isTerminalTop).hom).2 z
  erw [whole_top, pull_id]

theorem whole_comp (n : ℕ) (z : F.H n) :
    whole g b n (whole f a n z) = whole (g ≫ f) (compose f g a b) n z := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (F.cohomologyPresheafObjIsoH n isTerminalTop).hom).2 z
  refine (congrArg (whole g b n) (whole_top f a n y)).trans ?_
  refine (whole_top g b n _).trans ?_
  refine Eq.trans ?_ (whole_top (g ≫ f) (compose f g a b) n y).symm
  exact congrArg ((H.cohomologyPresheafObjIsoH n isTerminalTop).hom)
    (pull_comp f g a b n (U := ⊤) (V := ⊤) (W := ⊤) le_rfl le_rfl y)

theorem whole_congr {f' : Y ⟶ X} {a' : F ⟶ (push f').obj G}
    (e : f = f') (ha : HEq a a') (n : ℕ) : whole f a n = whole f' a' n := by
  subst f'
  rw [eq_of_heq ha]

variable {s : F ⟶ F} {t : G ⟶ G} {r : H ⟶ H}
  (e : s ≫ a = a ≫ (push f).map t) (d : t ≫ b = b ≫ (push g).map r)

/-- Direct-image comparison for the sheaf cokernel. -/
def modulo (e : s ≫ a = a ≫ (push f).map t) :
    cokernel s ⟶ (push f).obj (cokernel t) :=
  cokernel.desc s (a ≫ (push f).map (cokernel.π t)) (by
    rw [← Category.assoc, e, Category.assoc, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, comp_zero])

theorem modulo_comm :
    cokernel.π s ≫ modulo f a e = a ≫ (push f).map (cokernel.π t) :=
  cokernel.π_desc _ _ _

theorem regular (s : F ⟶ F) [Mono s] :
    (ShortComplex.mk _ _ (cokernel.condition s)).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

def sequence (s : F ⟶ F) [Mono s] :=
  Transfer.sheaf _ _ (regular s)

include e in
theorem whole_comm (n : ℕ) (z : F.H n) :
    whole f a n (Sheaf.H.map s n z) = Sheaf.H.map t n (whole f a n z) :=
  Transfer.pull_comm (pb f) (constantMap f) (mate f a) (mate_naturality f a a s t e).symm n z

variable [Mono s] [Mono t]

theorem whole_reduce (n : ℕ) (z : F.H n) :
    whole f (modulo f a e) n ((sequence s).reduce n z) =
      (sequence t).reduce n (whole f a n z) :=
  Transfer.pull_reduce (pb f) (constantMap f) (regular s) (regular t) (mate f a)
    (mate f (modulo f a e))
    (mate_naturality f a _ _ _ (modulo_comm f a e)).symm n z

/-- Naturality of the Bockstein for a continuous map and a commuting square
of sheaf morphisms. -/
theorem whole_connect (n : ℕ) (z : (cokernel s).H n) :
    whole f a (n + 1) ((sequence s).connect n z) =
      (sequence t).connect n (whole f (modulo f a e) n z) :=
  Transfer.pull_connect (pb f) (constantMap f) (regular s) (regular t) (mate f a)
    (mate f (modulo f a e)) (mate_naturality f a a s t e).symm
    (mate_naturality f a _ _ _ (modulo_comm f a e)).symm n z

theorem whole_sections (z : F.H 0) :
    Sheaf.H.equiv₀ G isTerminalTop (whole f a 0 z) =
      a.hom.app (op ⊤) (Sheaf.H.equiv₀ F isTerminalTop z) := by
  unfold whole Transfer.pull
  erw [AddMonoidHom.comp_apply, ← Sheaf.H.equiv₀_naturality]
  have h := Sheaf.H.equiv₀_pullback_sheafPullback
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y) (Opens.map f)
    isTerminalTop isTerminalTop F z
  refine (congrArg ((mate f a).hom.app (op ⊤)) h).trans ?_
  have he := ((adj f).homEquiv F G).apply_symm_apply a
  exact ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app (op ⊤)) he) _

omit [Mono s] [Mono t] in
theorem modulo_id_of_eq {f : X ⟶ X} {a : F ⟶ (push f).obj F}
    (hf : f = 𝟙 X) (ha : HEq a (𝟙 F)) (e : s ≫ a = a ≫ (push f).map s) :
    HEq (modulo f a e) (𝟙 (cokernel s)) := by
  subst f
  have h : a = 𝟙 F := eq_of_heq ha
  subst a
  apply heq_of_eq
  apply (cancel_epi (cokernel.π s)).mp
  erw [modulo_comm, Category.id_comp]

omit [Mono s] [Mono t] in
theorem modulo_comp_of_eq {f' : Z ⟶ X} {c : F ⟶ (push f').obj H}
    (hf : g ≫ f = f') (hc : HEq (compose f g a b) c)
    (l : s ≫ c = c ≫ (push f').map r) :
    HEq (compose f g (modulo f a e) (modulo g b d)) (modulo f' c l) := by
  subst f'
  have he := eq_of_heq hc
  subst c
  apply heq_of_eq
  apply (cancel_epi (cokernel.π s)).mp
  rw [modulo_comm]
  change cokernel.π s ≫ modulo f a e ≫ (push f).map (modulo g b d) =
    (a ≫ (push f).map b) ≫ (push f).map ((push g).map (cokernel.π r))
  rw [← Category.assoc, modulo_comm, Category.assoc,
    ← Functor.map_comp, modulo_comm, Functor.map_comp]
  exact (Category.assoc a ((push f).map b)
    ((push f).map ((push g).map (cokernel.π r)))).symm

theorem whole_comp_of_eq {f' : Z ⟶ X} {c : F ⟶ (push f').obj H}
    (hf : g ≫ f = f') (hc : HEq (compose f g a b) c) (n : ℕ) (x : F.H n) :
    whole g b n (whole f a n x) = whole f' c n x :=
  (whole_comp f g a b n x).trans (DFunLike.congr_fun (whole_congr _ _ hf hc n) x)

theorem whole_id_of_eq {f : X ⟶ X} {a : F ⟶ (push f).obj F}
    (hf : f = 𝟙 X) (ha : HEq a (𝟙 F)) (n : ℕ) (x : F.H n) :
    whole f a n x = x := by
  subst f
  have h : a = 𝟙 F := eq_of_heq ha
  subst a
  exact whole_id F n x

section Stages

variable {ι : Type v} [Preorder ι] {Y : ι → TopCat.{u}} {F : ∀ i, Ab (Y i)}
  {G : Ab X} {p : ∀ i, X ⟶ Y i} {f : ∀ {i j}, i ≤ j → (Y j ⟶ Y i)}
  (a : ∀ {i j} (e : i ≤ j), F i ⟶ (push (f e)).obj (F j))
  (b : ∀ i, F i ⟶ (push (p i)).obj G)
  (fid : ∀ i, f (le_refl i) = 𝟙 (Y i))
  (fc : ∀ {i j k} (e : i ≤ j) (d : j ≤ k), f d ≫ f e = f (e.trans d))
  (fac : ∀ {i j} (e : i ≤ j), p j ≫ f e = p i)
  (aid : ∀ i, HEq (a (le_refl i)) (𝟙 (F i)))
  (ac : ∀ {i j k} (e : i ≤ j) (d : j ≤ k),
    HEq (compose _ _ (a e) (a d)) (a (e.trans d)))
  (bc : ∀ {i j} (e : i ≤ j), HEq (compose _ _ (a e) (b j)) (b i))

include fid fc aid ac in
theorem directed (n : ℕ) :
    DirectedSystem (fun i ↦ (F i).H n) (fun _ _ e ↦ whole _ (a e) n) :=
  ⟨fun {i} ↦ whole_id_of_eq (fid i) (aid i) n,
    fun {_ _ _} e d ↦ whole_comp_of_eq _ _ (a e) (a d) (fc e d) (ac e d) n⟩

variable [Nonempty ι] [IsDirectedOrder ι] {s : ∀ i, F i ⟶ F i} {t : G ⟶ G}
  [∀ i, Mono (s i)] [Mono t]
  (ea : ∀ {i j} (e : i ≤ j), s i ≫ a e = a e ≫ (push (f e)).map (s j))
  (eb : ∀ i, s i ≫ b i = b i ≫ (push (p i)).map t)

include fid fc fac aid ac bc in
/-- For a system of abelian sheaves over a directed preorder, the
representation and detection tests for the cokernels imply the corresponding
integral tests in positive degrees. Only one quotient is needed. -/
theorem integral_stages
    (h₀ : ∀ y, ∃ i x, whole _ (b i) 0 x = y)
    (reps : ∀ n y, ∃ i x, whole _ (modulo _ (b i) (eb i)) n x = y)
    (detect : ∀ n i x, whole _ (modulo _ (b i) (eb i)) n x = 0 ↔
      ∃ j, ∃ e : i ≤ j, whole _ (modulo _ (a e) (ea e)) n x = 0)
    (tors : ∀ n i x, ∃ m : ℕ, (Sheaf.H.map (s i) (n + 1))^[m] x = 0)
    (tort : ∀ n y, ∃ m : ℕ, (Sheaf.H.map t (n + 1))^[m] y = 0) (n : ℕ) :
    (∀ y, ∃ i x, whole _ (b i) (n + 1) x = y) ∧
      (∀ i x, whole _ (b i) (n + 1) x = 0 ↔ ∃ j, ∃ e : i ≤ j, whole _ (a e) (n + 1) x = 0) := by
  classical
  let u (k : ℕ) (i j : ι) (e : i ≤ j) := whole _ (a e) k
  let v (k : ℕ) (i j : ι) (e : i ≤ j) := whole _ (modulo _ (a e) (ea e)) k
  let : ∀ k, DirectedSystem (fun i ↦ (F i).H k) (u k · · ·) :=
    directed a fid fc aid ac
  let : ∀ k, DirectedSystem (fun i ↦ (cokernel (s i)).H k) (v k · · ·) :=
    directed (F := fun i ↦ cokernel (s i)) (fun e ↦ modulo _ (a e) (ea e)) fid fc
      (fun i ↦ modulo_id_of_eq (fid i) (aid i) (ea (le_refl i)))
      (fun e d ↦ modulo_comp_of_eq _ _ (a e) (a d) (ea e) (ea d)
        (fc e d) (ac e d) (ea (e.trans d)))
  exact Transfer.integral_stages (M := fun k i ↦ (F i).H k)
    (U := fun k i ↦ (cokernel (s i)).H k) (N := G.H) (V := (cokernel t).H)
    (s := fun k i ↦ Sheaf.H.map (s i) k) (t := Sheaf.H.map t)
    u v (fun i ↦ sequence (s i)) (sequence t)
    (fun k _ _ e ↦ AddMonoidHom.ext fun x ↦ (whole_comm _ (a e) (ea e) k x).symm)
    (fun k _ _ e ↦ AddMonoidHom.ext fun x ↦ (whole_reduce _ (a e) (ea e) k x).symm)
    (fun k _ _ e ↦ AddMonoidHom.ext fun x ↦ (whole_connect _ (a e) (ea e) k x).symm)
    (fun k i ↦ whole _ (b i) k) (fun k i ↦ whole _ (modulo _ (b i) (eb i)) k)
    (fun k _ j e ↦ whole_comp_of_eq _ _ (a e) (b j) (fac e) (bc e) k)
    (fun k _ j e ↦ whole_comp_of_eq _ _ (modulo _ (a e) (ea e)) (modulo _ (b j) (eb j))
      (fac e) (modulo_comp_of_eq _ _ (a e) (b j) (ea e) (eb j) (fac e) (bc e) (eb _)) k)
    (fun k i ↦ whole_comm _ (b i) (eb i) k)
    (fun k i ↦ whole_reduce _ (b i) (eb i) k)
    (fun k i ↦ whole_connect _ (b i) (eb i) k)
    h₀ reps detect tors tort n

open scoped Classical
open AddCommGroup.DirectLimit

/-- The canonical map out of the direct limit in degree `n`. -/
def assembled (fac : ∀ {i j} (e : i ≤ j), p j ≫ f e = p i)
    (bc : ∀ {i j} (e : i ≤ j), HEq (compose _ _ (a e) (b j)) (b i)) (n : ℕ) :
    AddCommGroup.DirectLimit (fun i ↦ (F i).H n) (fun _ _ e ↦ whole _ (a e) n) →+ G.H n :=
  lift (fun i ↦ (F i).H n) (fun _ _ e ↦ whole _ (a e) n) (G.H n) (fun i ↦ whole _ (b i) n)
    (fun _ j e ↦ whole_comp_of_eq _ _ (a e) (b j) (fac e) (bc e) n)

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem assembled_of (n : ℕ) (i : ι) (x : (F i).H n) :
    assembled a b fac bc n
      (of (fun i ↦ (F i).H n) (fun _ _ e ↦ whole _ (a e) n) i x) =
        whole _ (b i) n x := lift_of ..

theorem assembled_bijective (n : ℕ)
    (sur : ∀ y, ∃ i x, whole _ (b i) n x = y)
    (ker : ∀ i x, whole _ (b i) n x = 0 ↔ ∃ j, ∃ e : i ≤ j, whole _ (a e) n x = 0) :
    Function.Bijective (assembled a b fac bc n) := by
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    have hz : assembled a b fac bc n (x - y) = 0 := by rw [map_sub, he, sub_self]
    generalize x - y = z at hz ⊢
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i z =>
      obtain ⟨j, e, h⟩ := (ker i z).mp ((assembled_of a b fac bc n i z).symm.trans hz)
      rw [← of_f e, h, map_zero]
  · intro y
    obtain ⟨i, x, h⟩ := sur y
    exact ⟨_, (assembled_of a b fac bc n i x).trans h⟩

include fid fc aid ac in
theorem integral_bijective
    (h₀ : ∀ y, ∃ i x, whole _ (b i) 0 x = y)
    (reps : ∀ n y, ∃ i x, whole _ (modulo _ (b i) (eb i)) n x = y)
    (detect : ∀ n i x, whole _ (modulo _ (b i) (eb i)) n x = 0 ↔
      ∃ j, ∃ e : i ≤ j, whole _ (modulo _ (a e) (ea e)) n x = 0)
    (tors : ∀ n i x, ∃ m : ℕ, (Sheaf.H.map (s i) (n + 1))^[m] x = 0)
    (tort : ∀ n y, ∃ m : ℕ, (Sheaf.H.map t (n + 1))^[m] y = 0) (n : ℕ) :
    Function.Bijective (assembled a b fac bc (n + 1)) :=
  (integral_stages a b fid fc fac aid ac bc ea eb h₀ reps detect tors tort n).elim
    (assembled_bijective a b fac bc (n + 1))

end Stages

end ScottishThirtyNine.Inverse
end
