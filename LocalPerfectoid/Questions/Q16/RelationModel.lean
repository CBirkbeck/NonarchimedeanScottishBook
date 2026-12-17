module

public import LocalPerfectoid.Questions.Q16.YonedaCover

/-! # Relations with a greatest compact piece up to finite sets

Use the closed profinite charts indexed by members containing a fixed
greatest member modulo finite sets. Their restrictions to any matching
test are clopen because the complement is cut out by finitely many
isolated points.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Site Set ScottishSixteen.ProfiniteChart

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {Y : Sheaf (vTopology p) (Type 1)} {X : Aff p}

theorem relation_probe (a : X ⟶ profinite p F K) (S : Set ℕ) :
    relation a a (inc p F S) (inc p F S) = (coord p F a : X.space.obj → K) ⁻¹' piece S := by
  ext x
  constructor
  · rintro ⟨W, u, v, h, _, z, rfl⟩
    change coord p F (u ≫ a) z ∈ piece S
    rw [h]
    exact coord_probe p F S (ptMap v z)
  · intro h
    obtain ⟨W, u, hu⟩ := closed_cut p F a (piece_closed S)
    obtain ⟨v, hv⟩ := probe_factor p F (u ≫ a) (A := S) (fun z ↦ by
      have hz : ptMap u z ∈ range (ptMap u) := ⟨z, rfl⟩
      rw [hu] at hz
      exact hz)
    exact ⟨W, u, v, hv.symm, hv.symm, by rw [hu]; exact h⟩

theorem relation_probe_open (a : X ⟶ profinite p F K) (S : Set ℕ)
    (h : (principalImage p F a \ S).Finite) :
    IsOpen (relation a a (inc p F S) (inc p F S)) := by
  let u : X.space.obj → K := coord p F a
  have he : u ⁻¹' piece S = (u ⁻¹' (pt '' (principalImage p F a \ S)))ᶜ := by
    ext z
    constructor
    · rintro hz ⟨n, hn, e⟩
      exact hn.2 (hz n e)
    · intro hz n e
      by_contra hn
      exact hz ⟨n, ⟨⟨z, e.symm⟩, hn⟩, e⟩
  have hc : Continuous u := (points F p K).symm.continuous.comp
    ((Perf.forget p).map a).hom.base.hom.continuous
  rw [relation_probe]
  change IsOpen (u ⁻¹' piece S)
  rw [he]
  exact ((h.image pt).isClosed.preimage hc).isOpen_compl

theorem relation_model (v w : vRep p (profinite p F K) ⟶ Y)
    (r : Y ⟶ vRep p (profinite p F K)) (hv : v ≫ r = 𝟙 _) (hw : w ≫ r = 𝟙 _)
    (I : Sys) (hI : SupportIdeal I) (ht : HasTop I)
    (he : agrees p F v w = I) : Nonempty (RelationCover v w) := by
  obtain ⟨A, hA, ha⟩ := ht
  let U := { S : Set ℕ // S ∈ I ∧ A ⊆ S }
  let f (i : U) := inc p F i.val
  have hdiag (Z : Aff p) (a b : Z ⟶ profinite p F K)
      (h : vMap p a ≫ v = vMap p b ≫ w) : a = b := by
    apply vMap_injective
    have h' := congrArg (· ≫ r) h
    rwa [Category.assoc, Category.assoc, hv, hw, Category.comp_id, Category.comp_id] at h'
  have hm (Z : Aff p) (a : Z ⟶ profinite p F K) (h : vMap p a ≫ v = vMap p a ≫ w) :
      principalImage p F a ∈ I := by
    rw [← he]
    exact principal_mem p F v w (by rw [he]; exact hI.fin finite_empty) a h
  refine ⟨⟨U, fun i ↦ closed p F i.val, f, f, fun i ↦ he.ge i.property.1, ?_, ?_⟩⟩
  · intro Z a b h i
    obtain rfl := hdiag Z a b h
    exact relation_probe_open p F a i.val
      ((ha _ (hm _ _ h)).subset (fun _ hn ↦ ⟨hn.1, fun hx ↦ hn.2 (i.property.2 hx)⟩))
  · intro Z a b h z
    obtain rfl := hdiag Z a b h
    refine ⟨⟨A ∪ principalImage p F a, hI.union hA (hm _ _ h), subset_union_left⟩, ?_⟩
    unfold f
    rw [relation_probe]
    exact fun _ hn ↦ Or.inr ⟨z, hn.symm⟩

theorem gluing_atlas {I : Sys} (hI : SupportIdeal I) (ht : HasTop I) :
    Nonempty (Atlas (vGluing p F I hI).Q) := by
  let Q := vGluing p F I hI
  let r := Q.po.desc (𝟙 _) (𝟙 _) rfl
  have hl : Q.left ≫ r = 𝟙 _ := Q.po.inl_desc _ _ _
  have hr : Q.right ≫ r = 𝟙 _ := Q.po.inr_desc _ _ _
  let v (i : Bool) := if i then Q.right else Q.left
  have htop : HasTop univ := ⟨univ, mem_univ _, by simp⟩
  have hu : SupportIdeal univ := ⟨fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, fun _ _ ↦ mem_univ _⟩
  have hsame (a : vRep p (profinite p F K) ⟶ Q.Q) : agrees p F a a = univ :=
    eq_univ_of_forall (fun _ ↦ rfl)
  have hcross : agrees p F Q.right Q.left = I := by
    refine Eq.trans ?_ Q.kernel
    exact Set.ext fun _ ↦ eq_comm
  have h (i j : Bool) : Nonempty (RelationCover (v i) (v j)) := by
    cases i <;> cases j
    · exact relation_model p F _ _ r hl hl _ hu htop (hsame Q.left)
    · exact relation_model p F _ _ r hl hr _ hI ht Q.kernel
    · exact relation_model p F _ _ r hr hl _ hI ht hcross
    · exact relation_model p F _ _ r hr hr _ hu htop (hsame Q.right)
  exact ⟨⟨Bool, fun _ ↦ profinite p F K, v, gluing_cover p F I hI, fun i j ↦ Classical.choice
    (h i j)⟩⟩

end ScottishSixteen.Support.Perf
end
