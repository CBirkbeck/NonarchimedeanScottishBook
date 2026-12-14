module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Analysis.Normed.Operator.Surjective
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Patching at a radial cut for Problem 30

We isolate the gluing step for the quotient by a fixed
element with nonzero scalar component. Only the rings on the two sides
have to be noetherian for the algebraic gluing. The maps from the union
to either piece need not be flat.
-/

@[expose] public section

namespace ScottishThirty.Patching

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- A relation on a tuple of elements. -/
def Relation {ι : Type} [Fintype ι] (g v : ι → A) : Prop :=
  ∑ i, v i * g i = 0

/-- Each relation over the overlap is a difference of relations from the two sides. -/
def Split (l : A →+* B) (r : A →+* C) (p : B →+* D) (q : C →+* D) : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → A) (z : ι → D),
    Relation (p ∘ l ∘ g) z →
    ∃ (u : ι → B) (v : ι → C), Relation (l ∘ g) u ∧ Relation (r ∘ g) v ∧
      ∀ i, p (u i) - q (v i) = z i

/-- Descent of membership in a finitely generated ideal through a pullback. -/
theorem descend (l : A →+* B) (r : A →+* C) (p : B →+* D) (q : C →+* D)
    (comm : ∀ x, p (l x) = q (r x))
    (separated : ∀ x y, l x = l y → r x = r y → x = y)
    (glue : ∀ b c, p b = q c → ∃ x, l x = b ∧ r x = c)
    (splitRel : Split l r p q)
    {ι : Type} [Fintype ι] (g : ι → A) (x : A)
    (hl : l x ∈ Ideal.span (Set.range (l ∘ g)))
    (hr : r x ∈ Ideal.span (Set.range (r ∘ g))) :
    x ∈ Ideal.span (Set.range g) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hl
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
  have rel : Relation (p ∘ l ∘ g) (fun i => p (a i) - q (b i)) := by
    have ea := congrArg p ha
    have eb := congrArg q hb
    simp only [map_sum, map_mul, Function.comp_apply, comm] at ea eb
    unfold Relation
    simp only [Function.comp_apply, sub_mul, Finset.sum_sub_distrib, comm, ea, eb, sub_self]
  obtain ⟨u, v, hu, hv, huv⟩ := splitRel g _ rel
  have match' (i : ι) : p (a i - u i) = q (b i - v i) := by
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr (huv i).symm
  choose c hc hc' using fun i => glue _ _ (match' i)
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, separated _ _ ?_ ?_⟩
  · unfold Relation at hu
    simp only [Function.comp_apply] at ha hu
    simp only [map_sum, map_mul, hc, sub_mul, Finset.sum_sub_distrib, ha, hu, sub_zero]
  · unfold Relation at hv
    simp only [Function.comp_apply] at hb hv
    simp only [map_sum, map_mul, hc', sub_mul, Finset.sum_sub_distrib, hb, hv, sub_zero]

/-- The finite generators of an extended ideal can be selected from the base ideal. -/
theorem finite_family [IsNoetherianRing B] (l : A →+* B) (I : Ideal A) :
    ∃ S : Set A, S.Finite ∧ S ⊆ I ∧ Ideal.map l I ≤ Ideal.span (l '' S) := by
  classical
  have hf : (Submodule.span B (l '' (I : Set A))).FG :=
    (isNoetherianRing_iff_ideal_fg B).mp inferInstance (Ideal.map l I)
  obtain ⟨T, hT, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  choose f hf hf' using fun t : T => hT t.property
  refine ⟨Set.range f, Set.finite_range f, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hf i
  change Submodule.span B (l '' (I : Set A)) ≤ _
  rw [heq]
  apply Submodule.span_mono
  intro t ht
  exact ⟨f ⟨t, ht⟩, Set.mem_range_self _, hf' ⟨t, ht⟩⟩

/-- Noetherianity of the union via gluing of relations at the overlap. -/
theorem noetherian [IsNoetherianRing B] [IsNoetherianRing C]
    (l : A →+* B) (r : A →+* C) (p : B →+* D) (q : C →+* D)
    (comm : ∀ x, p (l x) = q (r x))
    (separated : ∀ x y, l x = l y → r x = r y → x = y)
    (glue : ∀ b c, p b = q c → ∃ x, l x = b ∧ r x = c)
    (splitRel : Split l r p q) : IsNoetherianRing A := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨S, hs, hsI, hS⟩ := finite_family l I
  obtain ⟨T, ht, htI, hT⟩ := finite_family r I
  let E := S ∪ T
  have hE : E.Finite := hs.union ht
  let : Fintype E := hE.fintype
  have he : Set.range (Subtype.val : E → A) = E := Subtype.range_coe
  refine Submodule.fg_def.mpr ⟨E, hE, le_antisymm (Ideal.span_le.mpr (Set.union_subset hsI htI)) ?_⟩
  intro x hx
  rw [← he]
  apply descend l r p q comm separated glue splitRel
  · rw [Set.range_comp, he]
    exact Ideal.span_mono (Set.image_mono Set.subset_union_left) (hS (Ideal.mem_map_of_mem l hx))
  · rw [Set.range_comp, he]
    exact Ideal.span_mono (Set.image_mono Set.subset_union_right) (hT (Ideal.mem_map_of_mem r hx))

end ScottishThirty.Patching

namespace ScottishThirty.Patching
open ContinuousLinearMap

section Banach
variable {𝕜 B C D Z : Type} [NontriviallyNormedField 𝕜]
    [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
    [NormedAlgebra 𝕜 B] [NormedAlgebra 𝕜 C] [NormedAlgebra 𝕜 D]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [Module D Z] [IsScalarTower 𝕜 D Z]
    [IsBoundedSMul D Z] [Module.Finite D Z] [CompleteSpace B] [CompleteSpace C] [CompleteSpace Z]

/-- The difference map remains surjective on a finite Banach module
when we require each generator on either side to lie in a prescribed
dense set. This is an application of openness of surjectivity. -/
theorem dense_generators (p : B →L[𝕜] D) (q : C →L[𝕜] D)
    (diff : ∀ d, ∃ b c, p b - q c = d)
    (X Y : Set Z) (hX : Dense X) (hY : Dense Y) (z : Z) :
    ∃ (n : ℕ) (x y : Fin n → Z) (b : Fin n → B) (c : Fin n → C),
      (∀ i, x i ∈ X) ∧ (∀ i, y i ∈ Y) ∧
      ∑ i, (p (b i) • x i - q (c i) • y i) = z := by
  obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := D) (M := Z)
  let E := Fin n → B × C
  let U := Fin n → Z × Z
  let a : Fin n → E →L[𝕜] D := fun i => p.comp ((fst 𝕜 B C).comp (proj i))
  let b : Fin n → E →L[𝕜] D := fun i => q.comp ((snd 𝕜 B C).comp (proj i))
  let L : U →L[𝕜] E →L[𝕜] Z :=
    ∑ i, ((((lsmul 𝕜 D (E := Z)).comp (a i)).flip).comp ((fst 𝕜 Z Z).comp (proj i))
        - (((lsmul 𝕜 D (E := Z)).comp (b i)).flip).comp ((snd 𝕜 Z Z).comp (proj i)))
  have hL (u : U) (e : E) :
      L u e = ∑ i, (p (e i).1 • (u i).1 - q (e i).2 • (u i).2) := by
    simp [L, a, b]
    rfl
  have hs : Function.Surjective (L (fun i => (w i, w i))) := by
    intro t
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun D (v := w) (x := t)).mp
      (by rw [hw]; exact Submodule.mem_top)
    choose l r h using fun i => diff (d i)
    refine ⟨fun i => (l i, r i), ?_⟩
    rw [hL]
    simp only [← sub_smul, h, hd]
  have hd : Dense (Set.univ.pi fun _ : Fin n => X ×ˢ Y) :=
    dense_pi _ (fun _ _ => hX.prod hY)
  obtain ⟨u, hu, h⟩ := hd.exists_mem_open
    (TauCeti.isOpen_setOf_surjective_of_completeSpace.preimage L.continuous) ⟨_, hs⟩
  obtain ⟨e, he⟩ := (show Function.Surjective (L u) from h) z
  exact ⟨n, fun i => (u i).1, fun i => (u i).2, fun i => (e i).1, fun i => (e i).2,
    fun i => (hu i trivial).1, fun i => (hu i trivial).2, (hL u e).symm.trans he⟩

end Banach
end ScottishThirty.Patching

namespace ScottishThirty.Patching

variable {ι : Type} [Fintype ι] {R S : Type} [CommRing R] [CommRing S]

/-- The usual module of relations on a tuple. -/
def relations (g : ι → R) : Submodule R (ι → R) :=
  LinearMap.ker (Fintype.linearCombination R g)

theorem mem_relations {g v : ι → R} : v ∈ relations g ↔ Relation g v := by
  rw [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
  rfl

/-- Relations over the overlap which lift to a relation on the given side. -/
def liftable (p : R →+* S) (g : ι → R) (w : ι → S) : Set (relations w) :=
  {z | ∃ x, Relation g x ∧ ∀ i, p (x i) = z.val i}

/-- A sum with coefficients from one side still lifts to that side. -/
theorem liftable_sum (p : R →+* S) (g : ι → R) (w : ι → S)
    {n : ℕ} (v : Fin n → relations w) (hv : ∀ j, v j ∈ liftable p g w)
    (b : Fin n → R) : (∑ j, p (b j) • v j) ∈ liftable p g w := by
  choose a ha ha' using fun j => (show ∃ x, Relation g x ∧ ∀ i, p (x i) = (v j).val i from hv j)
  refine ⟨fun i => ∑ j, b j * a j i, ?_, ?_⟩
  · unfold Relation
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, show ∀ j, ∑ i, a j i * g i = 0 from ha, mul_zero, Finset.sum_const_zero]
  · intro i
    simp [map_sum, map_mul, ha', Finset.sum_apply]

/-- Flatness gives algebraic generation by lifted relations.
Density of the scalar map then gives density of the lifted relations. -/
theorem dense_liftable [TopologicalSpace S] [IsTopologicalRing S]
    (p : R →+* S) (hp : p.Flat) (hd : DenseRange p)
    (g : ι → R) (w : ι → S) (hw : ∀ i, p (g i) = w i) :
    Dense (liftable p g w) := by
  let _ := p.toAlgebra
  have : Module.Flat R S := hp
  intro z
  have hz : ∑ i, g i • z.val i = 0 := by
    have hz' := mem_relations.mp z.property
    simp_rw [Algebra.smul_def, show algebraMap R S = p from rfl, hw, mul_comm (w _)]
    exact hz'
  obtain ⟨k, a, y, ha, hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := R) (M := S) (f := g) (x := z.val) hz
  have hc (j : Fin k) : Relation g (fun i => a i j) := by
    unfold Relation
    simp_rw [mul_comm (a _ j)]
    exact hy j
  let v : Fin k → relations w := fun j => ⟨fun i => p (a i j), by
    rw [mem_relations, Relation]
    simp_rw [← hw, ← map_mul, ← map_sum]
    exact (congrArg p (show ∑ i, a i j * g i = 0 from hc j)).trans (map_zero p)⟩
  have hv (j : Fin k) : v j ∈ liftable p g w := ⟨_, hc j, fun i => rfl⟩
  let L (u : Fin k → S) : relations w := ∑ j, u j • v j
  have hL : Continuous L :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have he : L y = z := by
    apply Subtype.ext
    funext i
    rw [ha i]
    simp [L, v, Finset.sum_apply, Algebra.smul_def,
      show algebraMap R S = p from rfl, mul_comm]
  have hpi : Dense (Set.univ.pi fun _ : Fin k => Set.range p) := dense_pi _ (fun _ _ => hd)
  rw [← he]
  refine map_mem_closure hL (hpi y) ?_
  intro u hu
  choose b hb using fun j => hu j trivial
  have hu' : u = fun j => p (b j) := funext fun j => (hb j).symm
  rw [hu']
  exact liftable_sum p g w v hv b

end ScottishThirty.Patching

namespace ScottishThirty.Patching

variable {𝕜 A B C D : Type} [NontriviallyNormedField 𝕜] [CommRing A]
    [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
    [NormedAlgebra 𝕜 B] [NormedAlgebra 𝕜 C] [NormedAlgebra 𝕜 D]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace D] [IsNoetherianRing D]

/-- On a Banach pullback, flat, dense restrictions and surjectivity
of the scalar difference map suffice for gluing all relations. -/
theorem split_of_flat (l : A →+* B) (r : A →+* C)
    (p : B →ₐ[𝕜] D) (q : C →ₐ[𝕜] D) (hp : Continuous p) (hq : Continuous q)
    (comm : ∀ x, p (l x) = q (r x))
    (fp : p.toRingHom.Flat) (fq : q.toRingHom.Flat)
    (dp : DenseRange p) (dq : DenseRange q) (diff : ∀ d, ∃ b c, p b - q c = d) :
    Split l r p.toRingHom q.toRingHom := by
  intro ι _ g z hz
  let w := p.toRingHom ∘ l ∘ g
  have hc : IsClosed (relations w : Set (ι → D)) := by
    have he : (relations w : Set (ι → D)) = {x | ∑ i, x i * w i = 0} := by
      ext v
      exact mem_relations
    rw [he]
    exact isClosed_eq (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul continuous_const)) continuous_const
  have : CompleteSpace (relations w) := hc.completeSpace_coe
  have : IsBoundedSMul D (relations w) := by
    apply IsBoundedSMul.of_norm_smul_le
    intro a x
    change ‖a • x.val‖ ≤ ‖a‖ * ‖x.val‖
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro i
    exact norm_mul_le_of_le le_rfl (norm_le_pi_norm x.val i)
  have hX := dense_liftable p.toRingHom fp dp (l ∘ g) w (fun _ => rfl)
  have hY := dense_liftable q.toRingHom fq dq (r ∘ g) w (fun i => (comm (g i)).symm)
  let P : B →L[𝕜] D := ⟨p.toLinearMap, hp⟩
  let Q : C →L[𝕜] D := ⟨q.toLinearMap, hq⟩
  let t : relations w := ⟨z, mem_relations.mpr hz⟩
  obtain ⟨n, x, y, b, c, hx, hy, he⟩ := dense_generators P Q diff _ _ hX hY t
  obtain ⟨u, hu, hu'⟩ := liftable_sum p.toRingHom (l ∘ g) w x hx b
  obtain ⟨v, hv, hv'⟩ := liftable_sum q.toRingHom (r ∘ g) w y hy c
  refine ⟨u, v, hu, hv, fun i => ?_⟩
  rw [hu', hv']
  rw [Finset.sum_sub_distrib] at he
  exact congrArg (fun a : relations w => a.val i) he

/-- Noetherianity patches across a Banach pullback with dense flat
restrictions to the overlap and surjective difference map. -/
theorem noetherian_pullback [IsNoetherianRing B] [IsNoetherianRing C]
    (l : A →+* B) (r : A →+* C)
    (p : B →ₐ[𝕜] D) (q : C →ₐ[𝕜] D) (hp : Continuous p) (hq : Continuous q)
    (comm : ∀ x, p (l x) = q (r x))
    (separated : ∀ x y, l x = l y → r x = r y → x = y)
    (glue : ∀ b c, p b = q c → ∃ x, l x = b ∧ r x = c)
    (fp : p.toRingHom.Flat) (fq : q.toRingHom.Flat)
    (dp : DenseRange p) (dq : DenseRange q)
    (diff : ∀ d, ∃ b c, p b - q c = d) : IsNoetherianRing A :=
  noetherian l r p.toRingHom q.toRingHom comm separated glue
    (split_of_flat l r p q hp hq comm fp fq dp dq diff)

end ScottishThirty.Patching
