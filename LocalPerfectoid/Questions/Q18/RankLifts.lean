module
public import LocalPerfectoid.Questions.Q18.VariableSets

/-! # Lifting frames with locally finite rank over arbitrary small tests -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

variable {L K : AbSheaf (S := S)} {p n : ℕ}

/-- The coefficient maps are locally reductions in simultaneous coordinates.
The rank may vary between members of the cover. -/
def VariableReduction (f : L ⟶ K) (p n : ℕ) : Prop :=
  ∀ x : (overBase S).obj, ∃ (Y : Etale S) (y : (space Y).obj) (d : ℕ),
    Y.obj.hom.hom.base y = x ∧ Reduction f p d n Y

theorem VariableReduction.free {f : L ⟶ K} (h : VariableReduction f p n) :
    VariableFree K p n := by
  intro x
  obtain ⟨Y, y, d, hy, _, g, _⟩ := h x
  exact ⟨Y, y, d, hy, ⟨g⟩⟩

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

theorem rank_at {f : L ⟶ K} (h : VariableReduction f p n) (Z : Etale S) (z : (space Z).obj) :
    ∃ (T : Etale S) (u : T ⟶ Z) (t : (space T).obj) (k : ℕ),
      base u t = z ∧ Reduction f p k n T := by
  obtain ⟨Y, y, m, hy, e⟩ := h (Z.obj.hom.hom.base z)
  obtain ⟨A, B, l, s, _, _, hl, -, hp, hs, hq, hf⟩ := Chart.dominance (A := std S) (etale Y) y
  rw [hy] at hp
  obtain ⟨V, F, D, v, f, q, i, k, hF, hD, hv, hf', hi, -, ⟨d, hd⟩, hq', he⟩ :=
    test_chart hl.immersion (etale Z) z hp
  have ha : Good l (morphism (i.comp q)) :=
    ⟨V, F, v, f, q, morphism i, hF, hv, hf', hi, hq', morphism_comp i q⟩
  obtain ⟨E, u, j, -, -, hsur, sq⟩ := Chart.pull_full (i.comp q) s hs
  obtain ⟨c, hc⟩ := hsur hq d
  have h₁ : morphism j ≫ morphism s ≫ morphism l =
      (morphism u ≫ morphism (i.comp q)) ≫ morphism l := by rw [sq.w, Category.assoc]
  have h₂ : (morphism u ≫ k) ≫ Z.obj.hom =
      (morphism u ≫ morphism (i.comp q)) ≫ morphism l := by
    rw [Category.assoc, he, morphism_comp, Category.assoc, Category.assoc]
  obtain ⟨W, a, b, ha', ⟨w, hw⟩, hb⟩ :=
    Chart.factors_pull (morphism j) h₁ (p := c) (hf _)
  let ht := (ha.pull hs sq).et.isOpenImmersion_comp a
  let r : object ht ⟶ Z := over (a ≫ morphism u ≫ k)
    ((Category.assoc a _ _).trans (congrArg (a ≫ ·) h₂))
  let t : object ht ⟶ Y := over b hb
  refine ⟨_, r, w, m, ?_, e.pull t⟩
  change (a.hom ≫ (morphism u).hom ≫ k.hom).base w = _
  rw [PreAdicSpace.comp_base_apply, hw, PreAdicSpace.comp_base_apply]
  exact (congrArg k.hom.base hc).trans hd

theorem VariableReduction.lifts {f : L ⟶ K} (h : VariableReduction f p n) :
    HasLocalLifts f := by
  intro V hn w
  obtain ⟨x⟩ := hn
  obtain ⟨W, b, t, d, -, hb⟩ := rank_at h V x
  obtain ⟨v, hv⟩ := Reduction.surjective hb (K.obj.map b.op w)
  exact ⟨W, b, v, ⟨t⟩, hv⟩

variable [Fact p.Prime]

theorem rank_image {f : L ⟶ K} (h : VariableReduction f p n) (w : RankFrame L p (n + 1) U) :
    RankTest K p n U (fun j ↦ f.hom.app (op U) (w.val j)) := by
  constructor
  · intro d V b g m hn hm
    obtain ⟨v⟩ := hn
    obtain ⟨W, a, x, r, -, e, k, -⟩ := rank_at h V v
    have hdr := same_rank g k a (𝟙 W) x
    subst r
    let q := pullFrame (a ≫ b) (truncateFrame d w)
    have hy := basis_image (fibreMap f e (g.pull a) x)
      (fibreMap_surjective f h.lifts e (g.pull a) x) (test_point e (𝟙 W) q x)
    have he (j : Fin d) :
        fibreMap f e (g.pull a) x (e.coordinates (𝟙 W) (q.val j) x) = m j := by
      rw [apply_fibreMap]
      change g.coordinates (𝟙 W ≫ a)
        (f.hom.app (op W) (L.obj.map (a ≫ b).op (w.val j))) x = _
      rw [← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, op_comp,
        Functor.map_comp, AddCommGrpCat.comp_apply, hm j, show 𝟙 W ≫ a = a ≫ 𝟙 V by simp,
        g.natural, g.section_eq]
      rfl
    rw [← funext he]
    exact hy
  · intro V b d g j hj
    choose W a t r ht hr using rank_at h V
    have hc : Sieve.ofArrows W a ∈ etaleSite S V := by
      apply Precoverage.generate_mem_toGrothendieck
      rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
      exact fun v ↦ ⟨v, t v, ht v⟩
    apply ((forget_sheaf K) _ hc).isSeparatedFor.ext
    rintro X _ ⟨Z, c, l, ⟨v⟩, rfl⟩
    obtain ⟨e, k, -⟩ := hr v
    have hd := same_rank g k (a v) (𝟙 _) (t v)
    have he := w.property.2 (a v ≫ b) e j (hd ▸ hj)
    change K.obj.map (c ≫ a v).op (K.obj.map b.op (f.hom.app (op U) (w.val j))) =
      K.obj.map (c ≫ a v).op 0
    have hzero : K.obj.map (a v).op (K.obj.map b.op (f.hom.app (op U) (w.val j))) = 0 := by
      rw [← AddCommGrpCat.comp_apply, ← K.obj.map_comp, ← op_comp,
        ← AddCommGrpCat.comp_apply, ← f.hom.naturality, AddCommGrpCat.comp_apply, he, map_zero]
    rw [map_zero, op_comp, K.obj.map_comp, AddCommGrpCat.comp_apply, hzero, map_zero]

theorem rank_lift_at {f : L ⟶ K} (h : VariableReduction f p n)
    (w : RankFrame K p n U) (u : (space U).obj) :
    ∃ (W : Etale S) (b : W ⟶ U) (t : (space W).obj) (z : RankFrame L p (n + 1) W),
      base b t = u ∧ ∀ j, f.hom.app (op W) (z.val j) = K.obj.map b.op (w.val j) := by
  obtain ⟨Y, a, y, d, hy, l, g, -⟩ := rank_at h U u
  let q := pullFrame a (truncateFrame d w)
  obtain ⟨m, hm, hm'⟩ := basis_preimage (fibreMap f l g y)
    (fibreMap_surjective f h.lifts l g y) (test_point g (𝟙 Y) q y)
  let z : FullFrame L p d (n + 1) Y := ⟨_, const_frame l hm⟩
  let r j := f.hom.app (op Y) (z.val j) - q.val j
  obtain ⟨O, -, ho, hr⟩ := label_open g (𝟙 Y) r y
  let i := inc Y O
  refine ⟨sub Y O, i ≫ a, ⟨y, ho⟩, rankPull i (padFrame l z), ?_, ?_⟩
  · let t : (space (sub Y O)).obj := ⟨y, ho⟩
    have hit : base i t = y := ofRestrict_base_apply _ _ _
    exact (base_apply i a t).trans ((congrArg (base a) hit).trans hy)
  intro k
  by_cases hk : k < d
  · let j : Fin d := ⟨k, hk⟩
    change f.hom.app _ (L.obj.map i.op (if h : k < d then z.val ⟨k, h⟩ else 0)) = _
    rw [dite_eq_left hk]
    have he : g.coordinates (𝟙 Y) (r j) y = 0 := by
      dsimp only [r]
      rw [map_sub, sub_apply]
      exact sub_eq_zero.mpr (hm' j)
    have hzero := hr i (range_inc Y O).le j
    rw [he, map_zero] at hzero
    change f.hom.app _ (L.obj.map i.op (z.val j)) = _
    rw [← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, op_comp,
      Functor.map_comp, AddCommGrpCat.comp_apply]
    unfold r at hzero
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  · change f.hom.app _ (L.obj.map i.op (if h : k < d then z.val ⟨k, h⟩ else 0)) = _
    rw [dite_eq_right hk, map_zero, map_zero, w.property.2 _ (g.pull i) k (by omega)]

end ScottishEighteen.Affinoid.Site
end
