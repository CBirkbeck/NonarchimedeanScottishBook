module

public import LocalPerfectoid.Questions.Q16.ProAmbient

/-! # Equality before and after v-sheafification

For the two maps to the ambient quotient, equality over any
affinoid perfectoid test is independent of the choice of site.
The reverse implication uses the exact principal support bound in
the v-site and the closed chart factorization lemma.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Site Opposite

variable {p : ℕ} [Fact p.Prime]

theorem change {P Q : presheaf p} {f g : P ⟶ Q}
    (h : (sheaf (proTopology p)).map f = (sheaf (proTopology p)).map g) :
    (sheaf (vTopology p)).map f = (sheaf (vTopology p)).map g := by
  have hs : Presheaf.IsSheaf (vTopology p) (sheafify (vTopology p) Q) :=
    ((sheaf (vTopology p)).obj Q).property
  have hm := Presheaf.IsSheaf.of_le (pro_le_v p) hs
  have e : f ≫ toSheafify (proTopology p) Q = g ≫ toSheafify (proTopology p) Q := by
    rw [toSheafify_naturality, toSheafify_naturality]
    exact congrArg (fun m ↦ toSheafify (proTopology p) P ≫ m.hom) h
  have he := congrArg (· ≫ sheafifyLift (proTopology p) (toSheafify (vTopology p) Q) hm) e
  rw [Category.assoc, Category.assoc, toSheafify_sheafifyLift,
    toSheafify_naturality, toSheafify_naturality] at he
  exact Sheaf.hom_ext (sheafify_hom_ext _ _ _ hs he)

theorem injective {A B : Aff p} : Function.Injective (fun f : A ⟶ B ↦ pMap p f) :=
  fun _ _ h ↦ vMap_injective (change h)

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) (hI : SupportIdeal I)

def leg (b : Bool) := if b then (pGluing p F I hI).right else (pGluing p F I hI).left

def vleg (b : Bool) := if b then (vGluing p F I hI).right else (vGluing p F I hI).left

theorem change_forward {X : Aff p} (a b : X ⟶ profinite p F K)
    (h : pMap p a ≫ (pGluing p F I hI).left = pMap p b ≫ (pGluing p F I hI).right) :
    vMap p a ≫ (vGluing p F I hI).left = vMap p b ≫ (vGluing p F I hI).right := by
  let e := (Site.sub (inc p F) I).ι
  let f := uliftYoneda.{1}.map a ≫ Limits.pushout.inl e e
  let g := uliftYoneda.{1}.map b ≫ Limits.pushout.inr e e
  have he : (sheaf (proTopology p)).map f = (sheaf (proTopology p)).map g := by
    unfold f g
    rw [Functor.map_comp, Functor.map_comp]
    exact h
  have hv := change he
  unfold f g at hv
  rw [Functor.map_comp, Functor.map_comp] at hv
  exact hv

theorem change_iff {X : Aff p} (a b : X ⟶ profinite p F K) :
    pMap p a ≫ (pGluing p F I hI).left = pMap p b ≫ (pGluing p F I hI).right ↔
      vMap p a ≫ (vGluing p F I hI).left = vMap p b ≫ (vGluing p F I hI).right := by
  refine ⟨change_forward p F I hI a b, ?_⟩
  intro h
  let Q := vGluing p F I hI
  let r := Q.po.desc (𝟙 _) (𝟙 _) rfl
  have h₁ : Q.left ≫ r = 𝟙 _ := Q.po.inl_desc _ _ _
  have h₂ : Q.right ≫ r = 𝟙 _ := Q.po.inr_desc _ _ _
  have hd : a = b := by
    have ht := congrArg (· ≫ r) h
    rw [Category.assoc, Category.assoc, h₁, h₂, Category.comp_id, Category.comp_id] at ht
    exact vMap_injective ht
  subst b
  have hs := principal_mem p F Q.left Q.right (Q.kernel.ge (hI.fin Set.finite_empty)) a h
  have hm := (pGluing p F I hI).kernel.ge (Q.kernel.le hs)
  obtain ⟨u, hu⟩ := probe_factor p F a (A := principalImage p F a) (fun z n hn ↦ ⟨z, hn.symm⟩)
  unfold pMap
  rw [← hu, ← section_comp, Category.assoc, Category.assoc]
  exact congrArg (pMap p u ≫ ·) hm

theorem legs_iff {X : Aff p} (i j : Bool) (a b : X ⟶ profinite p F K) :
    pMap p a ≫ leg p F I hI i = pMap p b ≫ leg p F I hI j ↔
      vMap p a ≫ vleg p F I hI i = vMap p b ≫ vleg p F I hI j := by
  have diag (k : Bool) : pMap p a ≫ leg p F I hI k = pMap p b ≫ leg p F I hI k ↔
      vMap p a ≫ vleg p F I hI k = vMap p b ≫ vleg p F I hI k := by
    have monoLeg {C : Type 2} [Category.{1} C] {X Y Z : C} {f : X ⟶ Y} {u v : Y ⟶ Z}
        (h : IsPushout f f u v) (i : Bool) : Mono (if i then v else u) := by
      let r := h.desc (𝟙 _) (𝟙 _) rfl
      have hr : (if i then v else u) ≫ r = 𝟙 _ := by
        cases i
        · exact h.inl_desc _ _ _
        · exact h.inr_desc _ _ _
      exact mono_of_mono_fac hr
    have h₁ : Mono (leg p F I hI k) := monoLeg (pGluing p F I hI).po k
    have h₂ : Mono (vleg p F I hI k) := monoLeg (vGluing p F I hI).po k
    rw [cancel_mono, cancel_mono]
    exact ⟨fun h ↦ congrArg (vMap p) (injective h), fun h ↦ congrArg (pMap p) (vMap_injective h)⟩
  cases i <;> cases j
  · exact diag false
  · exact change_iff p F I hI a b
  · exact eq_comm.trans ((change_iff p F I hI b a).trans eq_comm)
  · exact diag true

end ScottishSixteen.Support.Perf.Etale
end
