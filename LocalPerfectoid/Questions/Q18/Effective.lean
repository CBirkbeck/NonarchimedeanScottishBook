module

public import LocalPerfectoid.Questions.Q18.Adic
public import TauCeti.RingTheory.Flat.EffectiveDescent
public import Mathlib.RingTheory.Etale.Descent

/-! # Effective descent for sheaves on finite étale algebras -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Effective

open CategoryTheory TauCeti.Algebra Algebra.TensorProduct
open scoped TensorProduct

variable {R : Type} [CommRing R] (F : CommAlgCat.FiniteEtale.{0} R ⥤ Type)

abbrev obj (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A] :=
  F.obj ⟨CommAlgCat.of R A, inferInstance, inferInstance⟩

variable {A B C S : Type} [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    [CommRing C] [Algebra R C] [Module.Finite R C] [Algebra.Etale R C]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S]

def run (f : B →ₐ[R] A) : obj F B → obj F A :=
  F.map (ObjectProperty.homMk (CommAlgCat.ofHom f))

theorem run_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (x : obj F A) :
    run F (g.comp f) x = run F g (run F f x) :=
  ConcreteCategory.congr_hom (F.map_comp (X := ⟨CommAlgCat.of R A, inferInstance, inferInstance⟩)
    (Y := ⟨CommAlgCat.of R B, inferInstance, inferInstance⟩)
      (Z := ⟨CommAlgCat.of R C, inferInstance, inferInstance⟩)
    (ObjectProperty.homMk (CommAlgCat.ofHom f)) (ObjectProperty.homMk (CommAlgCat.ofHom g))) x

theorem run_id (x : obj F A) : run F (AlgHom.id R A) x = x :=
  ConcreteCategory.congr_hom (F.map_id ⟨CommAlgCat.of R A, inferInstance, inferInstance⟩) x

variable [Algebra S B] [IsScalarTower R S B]

def Represents (S : Type) [CommRing S] [Algebra R S] [Algebra S B] [IsScalarTower R S B]
    (x : obj F B) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
    [Algebra S A] [IsScalarTower R S A] (y : obj F A),
    ∃! f : B →ₐ[S] A, run F (f.restrictScalars R) x = y

scoped instance tensor_etale : Algebra.Etale R (S ⊗[R] A) :=
  Algebra.Etale.comp R S _

omit [Module.Finite R S] [Algebra.Etale R S] in
theorem comm {x : obj F B} (h : Represents F S x)
    [Algebra S A] [IsScalarTower R S A] {f g : B →ₐ[S] A}
    (e : run F (f.restrictScalars R) x = run F (g.restrictScalars R) x) (b : B) :
    f b = g b := DFunLike.congr_fun ((h _).unique e rfl) b

theorem tensor_run (f : A →ₐ[R] C) (x : obj F A) :
    run F ((Algebra.TensorProduct.map (AlgHom.id S S) f).restrictScalars R)
      (run F (includeRight : A →ₐ[R] S ⊗[R] A) x) =
      run F (includeRight : C →ₐ[R] S ⊗[R] C) (run F f x) := by
  rw [← run_comp, ← run_comp]
  exact congrArg (fun j ↦ run F j x) (AlgHom.ext fun a ↦ by simp)

theorem datum {x : obj F B} (h : Represents F S x) :
    ∃ D : DescentDatum R S B,
      run F (D.coaction.restrictScalars R) x = run F includeRight x := by
  obtain ⟨θ, hθ, -⟩ := h (A := S ⊗[R] B) (run F includeRight x)
  refine ⟨⟨θ, ?_, ?_⟩, hθ⟩
  · intro b
    apply comm F h (f := (mulLeft (R := R) (S := S) (B := B)).comp θ) (g := AlgHom.id S B) _ b
    change run F (((mulLeft (R := R) (S := S) (B := B)).restrictScalars R).comp
      (θ.restrictScalars R)) x = run F (AlgHom.id R B) x
    rw [run_comp, hθ, ← run_comp]
    exact congrArg (fun j ↦ run F j x) (AlgHom.ext fun a ↦ by simp)
  · intro b
    apply comm F h (f := (Algebra.TensorProduct.map (AlgHom.id S S) (θ.restrictScalars R)).comp θ)
      (g := (Algebra.TensorProduct.map (AlgHom.id S S)
        (includeRight : B →ₐ[R] S ⊗[R] B)).comp θ) _ b
    have hh (k : B →ₐ[R] S ⊗[R] B) :
        run F (((Algebra.TensorProduct.map (AlgHom.id S S) k).comp θ).restrictScalars R) x =
          run F (includeRight : S ⊗[R] B →ₐ[R] S ⊗[R] (S ⊗[R] B)) (run F k x) := by
      change run F (((Algebra.TensorProduct.map (AlgHom.id S S) k).restrictScalars R).comp
        (θ.restrictScalars R)) x = _
      rw [run_comp, hθ, tensor_run]
    rw [hh, hh, hθ]

/-- The sheaf equalizer for a single surjective finite étale cover, expressed
using injectivity of the corresponding finite integral algebra map. -/
def Descent : Prop :=
  ∀ {A B : Type} [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (i : A →ₐ[R] B), Function.Injective i → Function.Injective (run F i) ∧
    ∀ x : obj F B,
      (∀ {C : Type} [CommRing C] [Algebra R C] [Module.Finite R C] [Algebra.Etale R C]
        (f g : B →ₐ[R] C), f.comp i = g.comp i → run F f x = run F g x) →
      ∃ y : obj F A, run F i y = x

variable [Module.FaithfullyFlat R S] (D : DescentDatum R S B)

omit [Module.Finite R B] [Algebra.Etale R B] [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R S] [Algebra.Etale R S] in
theorem compare (f g : B →ₐ[R] A) (e : f.comp D.descended.val = g.comp D.descended.val) :
    ∃ j : S ⊗[R] B →ₐ[R] A, j.comp (D.coaction.restrictScalars R) = f ∧
      j.comp includeRight = g := by
  let j := Algebra.TensorProduct.lift (f.comp (IsScalarTower.toAlgHom R S B)) g
    (fun _ _ ↦ Commute.all _ _)
  refine ⟨j, AlgHom.ext fun b ↦ ?_, AlgHom.ext fun b ↦ by simp [j]⟩
  obtain ⟨t, rfl⟩ := D.baseChangeEquiv.surjective b
  change j (D.coaction (D.baseChangeEquiv t)) = _
  rw [D.coaction_baseChangeEquiv]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    have ha : f a = g a := DFunLike.congr_fun e a
    simp [j, Algebra.smul_def, ha]

theorem descend_map {x : obj F B} (h : Represents F S x)
    (hd : run F (D.coaction.restrictScalars R) x = run F includeRight x)
    (y : obj F A) :
    ∃ f : D.descended →ₐ[R] A, ∃ j : B →ₐ[S] S ⊗[R] A,
      run F (j.restrictScalars R) x = run F includeRight y ∧
        (j.restrictScalars R).comp D.descended.val = includeRight.comp f := by
  obtain ⟨j, hj, -⟩ := h (A := S ⊗[R] A) (run F includeRight y)
  let E := DescentDatum.baseChange R S A
  have hj' (b : B) : E.coaction (j b) =
      Algebra.TensorProduct.map (AlgHom.id R S) (j.restrictScalars R) (D.coaction b) := by
    let t := Algebra.TensorProduct.map (AlgHom.id S S) (j.restrictScalars R)
    apply comm F h (f := E.coaction.comp j) (g := t.comp D.coaction) _ b
    change run F ((E.coaction.restrictScalars R).comp (j.restrictScalars R)) x =
      run F ((t.restrictScalars R).comp (D.coaction.restrictScalars R)) x
    rw [run_comp, run_comp, hd, hj]
    unfold t
    rw [tensor_run, hj, ← run_comp, ← run_comp]
    exact congrArg (fun k ↦ run F k y) (AlgHom.ext fun a ↦ by simp [E])
  let m : DescentDatum.Hom D E := ⟨j, hj'⟩
  let e : S ⊗[R] A ≃ₐ[S] S ⊗[R] A := AlgEquiv.refl
  have he' : ∀ a : A, e (1 ⊗ₜ[R] a) ∈ E.descended := fun a ↦ by simp [e, E]
  let a : A ≃ₐ[R] E.descended := E.equivDescended e he'
  refine ⟨a.symm.toAlgHom.comp m.descend, j, hj, AlgHom.ext fun b ↦ ?_⟩
  have he := congrArg (fun z : E.descended ↦ z.val) (a.apply_symm_apply (m.descend b)).symm
  change (m.descend b : S ⊗[R] A) = (a (a.symm (m.descend b)) : S ⊗[R] A) at he
  rw [DescentDatum.Hom.coe_descend_apply] at he
  exact he.trans (E.coe_equivDescended_apply e he' _)

variable [Module.Finite R D.descended] [Algebra.Etale R D.descended]

theorem universal {x : obj F B} (h : Represents F S x)
    (hd : run F (D.coaction.restrictScalars R) x = run F includeRight x)
    (hs : Descent F) {z : obj F D.descended} (hz : run F D.descended.val z = x) :
    Function.Bijective (fun f : D.descended →ₐ[R] A ↦ run F f z) := by
  have hinj : Function.Injective (includeRight : A →ₐ[R] S ⊗[R] A) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective A
  constructor
  · let j (f : D.descended →ₐ[R] A) :=
      (Algebra.TensorProduct.map (AlgHom.id S S) f).comp D.baseChangeEquiv.symm.toAlgHom
    have hj (f : D.descended →ₐ[R] A) :
        ((j f).restrictScalars R).comp D.descended.val = includeRight.comp f := by
      ext b
      simp [j]
    intro f g e
    have he : run F ((j f).restrictScalars R) x = run F ((j g).restrictScalars R) x := by
      rw [← hz, ← run_comp, ← run_comp, hj, hj, run_comp, run_comp]
      exact congrArg (run F _) e
    apply AlgHom.ext
    intro b
    apply hinj
    exact (DFunLike.congr_fun (hj f).symm b).trans
      ((comm F h he b).trans (DFunLike.congr_fun (hj g) b))
  · intro y
    obtain ⟨f, j, hj, hj'⟩ := descend_map F D h hd y
    refine ⟨f, (hs _ hinj).1 ?_⟩
    change run F (includeRight : A →ₐ[R] S ⊗[R] A) (run F f z) = _
    rw [← run_comp, ← hj', run_comp, hz, hj]

omit [Algebra.Etale R B] [Module.Finite R B] [Algebra.Etale R S] [Module.Finite R S] in
theorem finite_etale [Module.Finite S B] [Algebra.Etale S B] (d : DescentDatum R S B) :
    Module.Finite R d.descended ∧ Algebra.Etale R d.descended := by
  have : Module.Finite S (S ⊗[R] d.descended) :=
    Module.Finite.of_surjective d.baseChangeEquiv.symm.toLinearMap d.baseChangeEquiv.symm.surjective
  have : Algebra.Etale S (S ⊗[R] d.descended) := Algebra.Etale.of_equiv d.baseChangeEquiv.symm
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S,
    Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S⟩

/-- On an arbitrary base ring, a sheaf on finite étale algebras represented
over a finite étale surjection by a finite étale algebra descends effectively.
The comparison records both the descended section and its scalar extension. -/
theorem effective [Module.Finite S B] [Algebra.Etale S B] {x : obj F B}
    (h : Represents F S x) (hs : Descent F) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra R U) (_ : Module.Finite R U)
      (_ : Algebra.Etale R U) (z : obj F U) (i : U →ₐ[R] B) (e : S ⊗[R] U ≃ₐ[S] B),
      run F i z = x ∧ (∀ a, e (1 ⊗ₜ a) = i a) ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A],
        Function.Bijective (fun f : U →ₐ[R] A ↦ run F f z) := by
  obtain ⟨d, hd⟩ := datum F h
  obtain ⟨_, _⟩ := finite_etale d
  have hc {A : Type} [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
      (f g : B →ₐ[R] A) (e : f.comp d.descended.val = g.comp d.descended.val) :
      run F f x = run F g x := by
    obtain ⟨j, hj, hj'⟩ := compare d f g e
    rw [← hj, ← hj', run_comp, run_comp, hd]
  obtain ⟨z, hz⟩ := (hs d.descended.val (fun _ _ he ↦ Subtype.ext he)).2 x hc
  exact ⟨d.descended, _, _, _, _, z, d.descended.val, d.baseChangeEquiv, hz,
    fun a ↦ by simp, fun _ _ _ _ _ ↦ universal F d h hd hs hz⟩

end ScottishEighteen.Effective
end
