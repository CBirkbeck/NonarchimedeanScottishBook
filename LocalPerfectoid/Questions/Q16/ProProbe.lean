module

public import LocalPerfectoid.Questions.Q16.OpenProbe
public import LocalPerfectoid.Questions.Q16.ProbeIdeal
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale

/-! # Pro-étale presentations of all probe inclusions

Delete successively a finite set of the unwanted isolated points.
The intermediate inclusions are open immersions in Tau Ceti. We
verify the cofiltered limit property against all affinoid perfectoid
test objects, including those having nontrivial higher-rank points.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Opposite Set ScottishSixteen.ProfiniteChart

variable {p : ℕ} [Fact p.Prime]

/-- A pro-étale presentation indexed by finite subsets. The limit and
all étale stages take place in the category of affine perfectoid tests. -/
def PresentedEtale {X Y : Aff p} (f : X ⟶ Y) : Prop :=
  ∃ (D : (Finset ℕ)ᵒᵖ ⥤ Aff p) (c : Cone D) (e : c.pt ≅ X)
      (d : ∀ i, D.obj i ⟶ Y), Nonempty (IsLimit c) ∧
    (∀ i, AdicSpace.IsEtaleLocalDescription ((Perf.forget p).map (d i))) ∧
    (∀ {i j} (h : i ⟶ j), D.map h ≫ d j = d i) ∧
    ∀ i, c.π.app i ≫ d i = e.hom ≫ f

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

theorem mono_inc (S : Set ℕ) : Mono (inc p F S) where
  right_cancellation {Z} a b h :=
    mono_restriction F p (⟨Subtype.val, continuous_subtypeVal⟩ : C(piece S, K))
      (pull_surjective F _ Subtype.val_injective) (P := Z.integral) (hP := Z.sheafy) a b h

def forgetPiece {S T : Set ℕ} (h : S ⊆ T) : closed p F S ⟶ closed p F T :=
  (probe_factor p F (inc p F S) (A := T)
    (fun z n hn ↦ h (coord_probe p F S z n hn))).choose

@[reassoc] theorem forget_inc {S T : Set ℕ} (h : S ⊆ T) :
    forgetPiece p F h ≫ inc p F T = inc p F S :=
  (probe_factor p F (inc p F S) (A := T)
    (fun z n hn ↦ h (coord_probe p F S z n hn))).choose_spec

def stageSet (S : Set ℕ) (i : (Finset ℕ)ᵒᵖ) : Set ℕ := S ∪ (i.unop : Set ℕ)ᶜ

theorem stage_mono (S : Set ℕ) {i j : (Finset ℕ)ᵒᵖ} (h : i ⟶ j) :
    stageSet S i ⊆ stageSet S j :=
  fun _ hx ↦ hx.imp id fun hn hm ↦ hn (leOfHom h.unop hm)

theorem stage_clopen (S : Set ℕ) (i : (Finset ℕ)ᵒᵖ) : IsClopen (piece (stageSet S i)) := by
  refine ⟨piece_closed _, ?_⟩
  have h : piece (stageSet S i) = (pt '' (stageSet S i)ᶜ)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨n, hn, e⟩
      exact hn (hx _ e)
    · intro hx n e
      by_contra hn
      exact hx ⟨n, hn, e⟩
  have hf : ((stageSet S i)ᶜ).Finite :=
    i.unop.finite_toSet.subset (fun _ hx ↦ by by_contra hn; exact hx (Or.inr hn))
  rw [h]
  exact (hf.image pt).isClosed.isOpen_compl

theorem stage_etale (S : Set ℕ) (i : (Finset ℕ)ᵒᵖ) :
    AdicSpace.IsEtaleLocalDescription ((Perf.forget p).map (inc p F (stageSet S i))) := by
  let f := (Perf.forget p).map (inc p F (stageSet S i))
  have : PreAdicSpace.IsOpenImmersion f.hom :=
    open_immersion_of_clopen F p (stage_clopen S i)
  exact AdicSpace.IsEtaleLocalDescription.of_isOpenImmersion f (analytic F p K)

variable (S : Set ℕ)

def stages : (Finset ℕ)ᵒᵖ ⥤ Aff p where
  obj i := closed p F (stageSet S i)
  map h := forgetPiece p F (stage_mono S h)
  map_id i := by
    have := mono_inc p F (stageSet S i)
    rw [← cancel_mono (inc p F (stageSet S i)), forget_inc, Category.id_comp]
  map_comp {i j k} f g := by
    have := mono_inc p F (stageSet S k)
    rw [← cancel_mono (inc p F (stageSet S k)), forget_inc, Category.assoc, forget_inc, forget_inc]

def stageCone : Cone (stages p F S) where
  pt := closed p F S
  π :=
    { app := fun i ↦ forgetPiece p F (show S ⊆ stageSet S i from subset_union_left)
      naturality := by
        intro i j h
        change 𝟙 _ ≫ forgetPiece p F _ = forgetPiece p F _ ≫ forgetPiece p F (stage_mono S h)
        have := mono_inc p F (stageSet S j)
        rw [Category.id_comp, ← cancel_mono (inc p F (stageSet S j)), forget_inc,
          Category.assoc, forget_inc, forget_inc] }

theorem stage_limit : Nonempty (IsLimit (stageCone p F S)) := by
  let t := op (∅ : Finset ℕ)
  let b (c : Cone (stages p F S)) := c.π.app t ≫ inc p F (stageSet S t)
  have hb (c : Cone (stages p F S)) (i : (Finset ℕ)ᵒᵖ) :
      c.π.app i ≫ inc p F (stageSet S i) = b c := by
    let h : i ⟶ t := (homOfLE (Finset.empty_subset i.unop)).op
    have hh := c.w h
    change c.π.app i ≫ forgetPiece p F (stage_mono S h) = c.π.app t at hh
    unfold b
    erw [← hh, Category.assoc, forget_inc]
  have H (c : Cone (stages p F S)) : ∃ u : c.pt ⟶ closed p F S, u ≫ inc p F S = b c := by
    apply probe_factor
    intro z n hn
    let i := op ({n} : Finset ℕ)
    have hm : coord p F (b c) z ∈ piece (stageSet S i) := by
      rw [← hb c i]
      exact coord_probe p F _ (ptMap (c.π.app i) z)
    exact (hm n hn).resolve_right (by simp [i])
  choose u hu using H
  refine ⟨⟨u, ?_, ?_⟩⟩
  · intro c i
    have := mono_inc p F (stageSet S i)
    erw [← cancel_mono (inc p F (stageSet S i)), hb]
    exact (Category.assoc ..).trans ((congrArg (u c ≫ ·)
      (forget_inc p F (show S ⊆ stageSet S i from subset_union_left))).trans (hu c))
  · intro c v hv
    have := mono_inc p F S
    erw [← cancel_mono (inc p F S), hu]
    exact (congrArg (v ≫ ·) (forget_inc p F (show S ⊆ stageSet S t from
      subset_union_left)).symm).trans ((Category.assoc ..).symm.trans
      (congrArg (· ≫ inc p F (stageSet S t)) (hv t)))

theorem pro_probe : PresentedEtale (inc p F S) := by
  refine ⟨stages p F S, stageCone p F S, Iso.refl _, fun i ↦ inc p F (stageSet S i),
    stage_limit p F S, stage_etale p F S, fun h ↦ forget_inc p F (stage_mono S h), ?_⟩
  intro i
  exact (forget_inc p F (show S ⊆ stageSet S i from subset_union_left)).trans
    (Category.id_comp _).symm

end ScottishSixteen.Support.Perf
end
