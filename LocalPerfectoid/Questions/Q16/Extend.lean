module

public import LocalPerfectoid.Questions.Q16.Interpolation
public import LocalPerfectoid.Questions.Q16.Slice

/-! # Extension of compatible maps on a family of closed restrictions -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open TauCeti.Perfectoid CategoryTheory ScottishSixteen.ProfiniteChart Set Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {X A B Z : Aff p}

theorem jointly_faithful {ι : Type} {Y : ι → Aff p} (u : ∀ i, Y i ⟶ X)
    (hc : ∀ x, ∃ i, x ∈ range (ptMap (u i))) (a b : X.R)
    (he : ∀ i, pullRing (u i) a = pullRing (u i) b) : a = b := by
  apply sub_eq_zero.mp
  apply zero_of_supports
  intro x
  obtain ⟨i, y, rfl⟩ := hc x
  rw [pullRing_supp, map_sub, he i, sub_self]
  exact Ideal.zero_mem _

theorem jointly_integral {ι : Type} {Y : ι → Aff p} (u : ∀ i, Y i ⟶ X)
    (hc : ∀ x, ∃ i, x ∈ range (ptMap (u i))) (a : X.R)
    (he : ∀ i, pullRing (u i) a ∈ (Y i).integral.plus) : a ∈ X.integral.plus := by
  apply plus_of_small
  intro x
  obtain ⟨i, y, rfl⟩ := hc x
  let φ := ofPairHomEquiv X.sheafy (Y i).sheafy ((Perf.forget p).map (u i))
  have hh : affPoints X (ptMap (u i) y) = φ.spaComap (affPoints (Y i) y) := by
    have h := ofPairHomeomorph_comapOfPair_apply X.sheafy (Y i).sheafy φ y
    dsimp only [φ] at h
    erw [comapOfPair_ofPairHomEquiv] at h
    exact h
  rw [hh, Pair.Hom.spaComap_val, comap_vle, map_one]
  exact ((mem_spa_iff _ _).mp (affPoints (Y i) y).property).2 _ (he i)

theorem relative_continuous (f : Z ⟶ A) (r : X ⟶ A) (l : Z.R →+* X.R)
    (hr : l.comp (pullRing f) = pullRing r)
    (hl : ∀ a ∈ Z.integral.plus, l a ∈ X.integral.plus) : Continuous l := by
  have : IsUniform X.R := IsPerfectoidTateRing.isUniform p
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A.R)
  have ht : IsTopologicallyNilpotent (pullRing r π) := by
    unfold pullRing
    exact hπ.isTopologicallyNilpotent.map (ofPairHomEquiv A.sheafy X.sheafy r).continuous_toRingHom
  apply continuous_of_continuousAt_zero l
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨m, hm⟩ := (IsUniform.isBounded_powerBoundedSubring (A := X.R)).exists_pow_mul_subset ht hU
  let w := ((hπ.isUnit.map (pullRing f)).pow m).unit
  have h : (fun z : Z.R ↦ (↑w⁻¹ : Z.R) * z) ⁻¹' (Z.integral.plus : Set Z.R) ∈ 𝓝 0 :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (Z.integral.isRingOfIntegralElements.isOpen.mem_nhds (by
        change (↑w⁻¹ : Z.R) * 0 ∈ Z.integral.plus
        rw [mul_zero]
        exact Z.integral.plus.zero_mem))
  change l ⁻¹' U ∈ 𝓝 0
  apply Filter.mem_of_superset h
  intro z hz
  have h' := hm (Set.mul_mem_mul (Set.mem_singleton (pullRing r π ^ m))
    (X.integral.isRingOfIntegralElements.le_powerBoundedSubring (hl _ hz)))
  have he : pullRing r π ^ m = l (w : Z.R) := by
    rw [← hr, RingHom.comp_apply, ← map_pow]
    rfl
  rw [he, ← map_mul] at h'
  change l z ∈ U
  simpa using h'

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharP F p] [IsPerfectoidField p F] (q : X ⟶ profinite p F K)
    {I : Sys} {T : Set ℕ}

theorem extend_pair (hI : SupportIdeal I) (hT : T ∈ orth (orth I))
    (hq : ∀ x, coord p F q x ∈ piece T)
    (r : X ⟶ A) (s : X ⟶ B) (f : Z ⟶ A) (g : Z ⟶ B)
    (hmono : ∀ (W : Aff p) (u v : W ⟶ Z), u ≫ f = v ≫ f → u ≫ g = v ≫ g → u = v)
    (h : ∀ S ∈ I, ∀ (Y : Aff p) (u : Y ⟶ X), (∀ y, coord p F (u ≫ q) y ∈ piece S) →
      ∃ e : Y ⟶ Z, e ≫ f = u ≫ r ∧ e ≫ g = u ≫ s) :
    ∃ e : X ⟶ Z, e ≫ f = r ∧ e ≫ g = s := by
  choose Y u hu hsurj _ using fun i : I ↦ closed_slice p F q (piece_closed i.val)
  choose v hv hw using fun i : I ↦ h _ i.property _ (u i) (fun y ↦ by
    have hy : ptMap (u i) y ∈ range (ptMap (u i)) := ⟨y, rfl⟩
    rw [hu i] at hy
    exact hy)
  have hc (x) : ∃ i, x ∈ range (ptMap (u i)) := by
    by_cases he : ∃ n, pt n = coord p F q x
    · obtain ⟨n, hn⟩ := he
      refine ⟨⟨{n}, hI.fin (finite_singleton _)⟩, ?_⟩
      rw [hu, mem_preimage, ← hn]
      exact pt_piece.mpr rfl
    · refine ⟨⟨∅, hI.fin finite_empty⟩, ?_⟩
      rw [hu]
      exact fun n hn ↦ (he ⟨n, hn⟩).elim
  have lift (a : Z.R) : ∃ b : X.R, ∀ i, pullRing (u i) b = pullRing (v i) a := by
    choose c hca using fun i ↦ hsurj i (pullRing (v i) a)
    choose i hi using hc
    have compat (x) (i j : I) (hx : x ∈ range (ptMap (u i))) (hy : x ∈ range (ptMap (u j))) :
        c i - c j ∈ stalkIdeal X x := by
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨z, hz⟩ := hy
      obtain ⟨W, l, t, sq, hp⟩ := fibre _ _ _ (u i) (u j)
      obtain ⟨z', hy', _⟩ := hp _ _ hz.symm
      have he : l ≫ u i = t ≫ u j := sq.w
      have e : l ≫ v i = t ≫ v j :=
        hmono _ _ _ (by rw [Category.assoc, Category.assoc, hv, hv, ← Category.assoc,
          ← Category.assoc, he]) (by rw [Category.assoc, Category.assoc, hw, hw,
          ← Category.assoc, ← Category.assoc, he])
      have hh := congrArg pullRing e
      rw [pullRing_comp, pullRing_comp] at hh
      unfold stalkIdeal
      rw [← hy', pullRing_supp, pullRing_supp, map_sub, map_sub, hca,
        show pullRing l (pullRing (u i) (c j)) = pullRing t (pullRing (u j) (c j)) by
          have u' := congrArg pullRing he
          rw [pullRing_comp, pullRing_comp] at u'
          exact RingHom.congr_fun u' _, hca, show pullRing l (pullRing (v i) a) =
          pullRing t (pullRing (v j) a) from RingHom.congr_fun hh a, sub_self]
      exact Ideal.zero_mem _
    obtain ⟨b, hb⟩ := interpolate p F q hI hT hq (fun x ↦ c (i x)) (by
      intro S hS
      refine ⟨c ⟨S, hS⟩, fun x hx ↦ compat x _ _ ?_ (hi x)⟩
      rw [hu]
      exact hx)
    refine ⟨b, fun j ↦ ?_⟩
    rw [← hca, ← sub_eq_zero, ← map_sub]
    apply zero_of_supports
    intro y
    apply (pullRing_supp (u j) y (b - c j)).mp
    have h := compat (ptMap (u j) y) j _ ⟨y, rfl⟩ (hi _)
    have he := (stalkIdeal X (ptMap (u j) y)).sub_mem (hb (ptMap (u j) y)) h
    convert he using 1
    ring
  choose l hl using lift
  let φ : Z.R →+* X.R := {
    toFun := l
    map_one' := jointly_faithful u hc _ _ (by intro i; rw [hl, map_one, map_one])
    map_mul' := by
      intro x y; apply jointly_faithful u hc; intro i; rw [hl, map_mul, map_mul, hl, hl]
    map_zero' := jointly_faithful u hc _ _ (by intro i; rw [hl, map_zero, map_zero])
    map_add' := by
      intro x y; apply jointly_faithful u hc; intro i; rw [hl, map_add, map_add, hl, hl] }
  have he {A : Aff p} (f : Z ⟶ A) (r : X ⟶ A) (h : ∀ i, v i ≫ f = u i ≫ r) :
      φ.comp (pullRing f) = pullRing r := by
    apply RingHom.ext
    intro a
    apply jointly_faithful u hc
    intro i
    change pullRing (u i) (l (pullRing f a)) = _
    rw [hl]
    have hm := congrArg pullRing (h i)
    rw [pullRing_comp, pullRing_comp] at hm
    exact RingHom.congr_fun hm _
  have hint (a) (ha : a ∈ Z.integral.plus) : φ a ∈ X.integral.plus := by
    apply jointly_integral u hc
    intro i
    change pullRing (u i) (l a) ∈ _
    rw [hl]
    exact (ofPairHomEquiv Z.sheafy (Y i).sheafy (v i)).map_mem_plus _ ha
  let ψ : Pair.Hom Z.integral X.integral := {
    toRingHom := φ
    continuous_toRingHom := relative_continuous f r _ (he f r hv) hint
    map_mem_plus := hint }
  let e : X ⟶ Z := comapOfPair Z.sheafy X.sheafy ψ
  have hp : pullRing e = φ := by
    unfold pullRing e
    erw [ofPairHomEquiv_comapOfPair]
  refine ⟨e, pullRing_injective ?_, pullRing_injective ?_⟩
  · rw [pullRing_comp, hp, he f r hv]
  · rw [pullRing_comp, hp, he g s hw]

end ScottishSixteen.Support.Perf.Etale
end
