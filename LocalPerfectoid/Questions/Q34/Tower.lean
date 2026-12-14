module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Piecewise

/-!
# The tower in Nonarchimedean Scottish Book Problem 40

The stage numbered `n` has a copy of a pointed topological space `Y` at
each `k < n`, and a point at all other indices, including infinity.
The first copy is numbered zero. We use the actual inverse limit, i.e.
the compatible families with their subspace topology inside the product.

This file proves the topological construction, the stabilisation of each
fibre, and the neighbourhood and density obstructions used in the proposed
adic example. It does not construct the adic space of a perfectoid projective
line or the tilde-limit functor in Lean.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook.Tower

open Set Filter Topology

/-- The convergent sequence with its limit. -/
inductive Base
  | pt (k : ℕ)
  | infinity
  deriving DecidableEq

open Base

instance : TopologicalSpace Base where
  IsOpen s := infinity ∈ s → ∀ᶠ k in atTop, pt k ∈ s
  isOpen_univ _ := Eventually.of_forall fun _ => mem_univ _
  isOpen_inter _ _ hs ht hi := (hs hi.1).and (ht hi.2)
  isOpen_sUnion _ h hi := by
    obtain ⟨s, hs, hi⟩ := mem_sUnion.mp hi
    exact (h s hs hi).mono fun _ hk => mem_sUnion.mpr ⟨s, hs, hk⟩

theorem point_limit : Tendsto pt atTop (𝓝 infinity) :=
  tendsto_nhds.mpr fun _ ho hi => ho hi

theorem point_clopen (k : ℕ) : IsClopen ({pt k} : Set Base) := by
  constructor
  · apply isOpen_compl_iff.mp
    intro _
    exact (eventually_gt_atTop k).mono fun i hi => by simp [hi.ne']
  · intro h
    cases (show infinity = pt k from h)

instance : TotallySeparatedSpace Base := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hne
  cases x with
  | pt k => exact ⟨_, point_clopen k, rfl, fun h => hne (Eq.symm h)⟩
  | infinity =>
    cases y with
    | infinity => exact False.elim (hne rfl)
    | pt k => exact ⟨_, (point_clopen k).compl, hne, fun h => h rfl⟩

instance : CompactSpace Base := by
  classical
  apply isCompact_univ_iff.mp
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hU hcov
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ infinity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (point_limit.eventually ((hU i).mem_nhds hi))
  have hex : ∀ k, ∃ j, pt k ∈ U j := fun k => mem_iUnion.mp (hcov (mem_univ _))
  choose j hj using hex
  refine ⟨insert i ((Finset.range N).image j), ?_⟩
  rintro (k | _) _
  · rcases lt_or_ge k N with h | h
    · exact mem_iUnion₂.mpr ⟨j k, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)), hj k⟩
    · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self .., hN k h⟩
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self .., hi⟩

/-- At stage `n` these are the indices where a component has appeared. -/
def active (n : ℕ) : Base → Prop
  | pt k => k < n
  | infinity => False

instance (n : ℕ) (s : Base) : Decidable (active n s) := by
  cases s with
  | pt k => exact inferInstanceAs (Decidable (k < n))
  | infinity => exact isFalse id

theorem active_mono {m n : ℕ} (hmn : m ≤ n) {s : Base} (h : active m s) :
    active n s := by
  cases s with
  | infinity => exact False.elim h
  | pt k => exact lt_of_lt_of_le h hmn

theorem active_clopen (n : ℕ) : IsClopen {s | active n s} := by
  constructor
  · apply isOpen_compl_iff.mp
    intro _
    exact (eventually_ge_atTop n).mono fun k hk => Nat.not_lt.mpr hk
  · intro h
    exact False.elim h

variable {Y : Type*} (o : Y)

/-- Realisation as a subspace of `Base × Y`. The marked point `o` codes a
singleton fibre at every index where the component has not yet appeared. -/
abbrev Stage (n : ℕ) := {a : Base × Y // ¬ active n a.1 → a.2 = o}

/-- Collapse all components not yet visible at stage `n`. -/
def collapse (n : ℕ) (a : Base × Y) : Stage o n :=
  ⟨(a.1, if active n a.1 then a.2 else o), fun h => ite_eq_right h⟩

@[simp] theorem collapse_val (n : ℕ) (x : Stage o n) : collapse o n x.val = x := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  by_cases h : active n x.val.1
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (x.property h).symm

@[simp] theorem collapse_collapse {m n : ℕ} (h : m ≤ n) (a : Base × Y) :
    collapse o m (collapse o n a).val = collapse o m a := by
  by_cases hm : active m a.1
  · simp [collapse, hm, active_mono h hm]
  · simp [collapse, hm]

/-- The map from any later stage to an earlier one. -/
def down {m n : ℕ} (_h : m ≤ n) (x : Stage o n) : Stage o m :=
  collapse o m x.val

theorem down_self (n : ℕ) (x : Stage o n) : down o le_rfl x = x := collapse_val o n x

theorem down_comp {l m n : ℕ} (h : l ≤ m) (j : m ≤ n) (x : Stage o n) :
    down o h (down o j x) = down o (h.trans j) x :=
  collapse_collapse o h x.val

theorem down_surjective {m n : ℕ} (h : m ≤ n) : Function.Surjective (down o h) := by
  intro x
  exact ⟨collapse o n x.val, (collapse_collapse o h x.val).trans (collapse_val o m x)⟩

section Topology
variable [TopologicalSpace Y]

theorem continuous_collapse (n : ℕ) : Continuous (collapse o n) := by
  have hcl : IsClopen {a : Base × Y | active n a.1} :=
    (active_clopen n).preimage continuous_fst
  exact (continuous_fst.prodMk (Continuous.if (by
    intro a ha
    rw [isClopen_iff_frontier_eq_empty.mp hcl] at ha
    exact ha.elim) continuous_snd continuous_const)).subtype_mk _

theorem continuous_down {m n : ℕ} (h : m ≤ n) : Continuous (down o h) :=
  (continuous_collapse o m).comp continuous_subtypeVal

instance [CompactSpace Y] (n : ℕ) : CompactSpace (Stage o n) := by
  apply isCompact_univ_iff.mp
  have h : Function.Surjective (collapse o n) := fun x => ⟨_, collapse_val o n x⟩
  rw [← Set.range_eq_univ.mpr h]
  exact isCompact_range (continuous_collapse o n)

/-- Stage zero is canonically the profinite base. -/
def zeroHomeo : Stage o 0 ≃ₜ Base where
  toFun x := x.val.1
  invFun s := collapse o 0 (s, o)
  left_inv x := by
    have h : ¬active 0 x.val.1 := by
      cases x.val.1 with
      | pt k => exact Nat.not_lt_zero k
      | infinity => exact id
    have he : (x.val.1, o) = x.val := Prod.ext (by rfl) (x.property h).symm
    exact (congrArg (collapse o 0) he).trans (collapse_val o 0 x)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtypeVal
  continuous_invFun := (continuous_collapse o 0).comp (continuous_id.prodMk continuous_const)

theorem stage_fibre_clopen (n k : ℕ) :
    IsClopen {x : Stage o n | x.val.1 = pt k} :=
  (point_clopen k).preimage (continuous_fst.comp continuous_subtypeVal)

/-- Even inverse images of arbitrary compact subsets are compact when the
component is quasi-compact. This does not need Hausdorffness of the stages. -/
theorem compact_preimage_down [CompactSpace Y] {m n : ℕ} (h : m ≤ n)
    {V : Set (Stage o m)} (hV : IsCompact V) : IsCompact (down o h ⁻¹' V) := by
  let f : Stage o m × Y → Stage o n := fun a =>
    collapse o n (a.1.val.1, if active m a.1.val.1 then a.1.val.2 else a.2)
  have hc : Continuous f := by
    have hπ : Continuous (fun a : Stage o m × Y => a.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hcl : IsClopen {a : Stage o m × Y | active m a.1.val.1} :=
      (active_clopen m).preimage hπ.fst
    exact (continuous_collapse o n).comp
      (hπ.fst.prodMk (Continuous.if (by
        intro a ha
        rw [isClopen_iff_frontier_eq_empty.mp hcl] at ha
        exact ha.elim) hπ.snd continuous_snd))
  have he : down o h ⁻¹' V = f '' (V ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(down o h z, z.val.2), ⟨hz, trivial⟩, ?_⟩
      have he : (z.val.1, if active m z.val.1 then
          (if active m z.val.1 then z.val.2 else o) else z.val.2) = z.val := by
        by_cases ht : active m z.val.1 <;> simp [ht]
      exact (congrArg (collapse o n) he).trans (collapse_val o n z)
    · rintro ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
      have he : down o h (f (x,y)) = x := by
        unfold f down
        rw [collapse_collapse o h]
        apply Subtype.ext
        by_cases ht : active m x.val.1
        · simp [collapse, ht]
        · simp [collapse, ht, ← x.property ht]
      exact show down o h (f (x,y)) ∈ V from he.symm ▸ hx
  rw [he]
  exact (hV.prod isCompact_univ).image hc

theorem down_spectral [CompactSpace Y] {m n : ℕ} (h : m ≤ n) :
    IsSpectralMap (down o h) :=
  ⟨continuous_down o h, fun _ _ => compact_preimage_down o h⟩

end Topology

/-- Fibre of one stage over a base point. -/
abbrev Fibre (n : ℕ) (s : Base) := {x : Stage o n // x.val.1 = s}

/-- Transition on a fixed fibre. -/
def fibreDown {m n : ℕ} (h : m ≤ n) {s : Base} (x : Fibre o n s) : Fibre o m s :=
  ⟨down o h x.val, x.property⟩

theorem fibre_subsingleton {n : ℕ} {s : Base} (h : ¬ active n s) :
    Subsingleton (Fibre o n s) := by
  constructor
  intro x y
  have e (z : Fibre o n s) : z.val.val = (s, o) := by
    apply Prod.ext
    · exact z.property
    · exact z.val.property (by rw [z.property]; exact h)
  exact Subtype.ext (Subtype.ext ((e x).trans (e y).symm))

theorem fibre_infinity (n : ℕ) : Subsingleton (Fibre o n infinity) :=
  fibre_subsingleton o (fun h => h)

theorem fibre_nonempty (n : ℕ) (s : Base) : Nonempty (Fibre o n s) :=
  ⟨⟨collapse o n (s, o), rfl⟩⟩

section Stabilisation
variable [TopologicalSpace Y]

/-- The explicit homeomorphism to the fixed component after its first appearance. -/
def fibreHomeo {n : ℕ} {s : Base} (h : active n s) : Fibre o n s ≃ₜ Y where
  toFun x := x.val.val.2
  invFun y := ⟨⟨(s,y), fun hn => (hn h).elim⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  continuous_invFun := ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _

theorem fibreDown_identity {m n : ℕ} {s : Base} (h : m ≤ n) (hs : active m s)
    (x : Fibre o n s) :
    fibreHomeo o hs (fibreDown o h x) = fibreHomeo o (active_mono h hs) x :=
  ite_eq_left (show active m x.val.val.1 by rw [x.property]; exact hs)

theorem eventually_constant_fibres (k : ℕ) :
    ∀ᶠ m in atTop, ∀ (n : ℕ) (h : m ≤ n),
      ∃ (f : Fibre o m (pt k) ≃ₜ Y) (g : Fibre o n (pt k) ≃ₜ Y),
        ∀ x, f (fibreDown o h x) = g x := by
  filter_upwards [eventually_gt_atTop k] with m hm n h
  have hs : active m (pt k) := hm
  exact ⟨fibreHomeo o hs, fibreHomeo o (active_mono h hs), fibreDown_identity o h hs⟩

end Stabilisation

/-- Inverse limit, with the subspace topology induced by the product of all stages. -/
abbrev Limit := {x : ∀ n, Stage o n // ∀ m n (h : m ≤ n), down o h (x n) = x m}

/-- The compatible system associated to a choice of index and component point. -/
def thread (s : Base) (y : Y) : Limit o :=
  ⟨fun n => collapse o n (s,y), fun _ _ h => collapse_collapse o h _⟩

def index (x : Limit o) : Base := (x.val 0).val.1

theorem stage_index (x : Limit o) (n : ℕ) : (x.val n).val.1 = index o x :=
  congrArg (fun a : Stage o 0 => a.val.1) (x.property 0 n (Nat.zero_le n))

theorem stage_component (x : Limit o) {k : ℕ} (hx : index o x = pt k)
    {m n : ℕ} (hm : k < m) (hn : k < n) : (x.val m).val.2 = (x.val n).val.2 := by
  have he (i : ℕ) (hi : k < i) (hb : i ≤ max m n) :
      (x.val i).val.2 = (x.val (max m n)).val.2 := by
    rw [← x.property i (max m n) hb]
    exact ite_eq_left (show active i (x.val (max m n)).val.1 by
      rw [stage_index, hx]
      exact hi)
  exact (he m hm (le_max_left ..)).trans (he n hn (le_max_right ..)).symm

theorem thread_at_component (x : Limit o) {k : ℕ} (hx : index o x = pt k) :
    thread o (pt k) (x.val (k+1)).val.2 = x := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  apply Prod.ext
  · exact ((stage_index o x n).trans hx).symm
  · by_cases h : active n (pt k)
    · exact (ite_eq_left h).trans (stage_component o x hx (Nat.lt_succ_self k) h)
    · exact (ite_eq_right h).trans ((x.val n).property (by rw [stage_index, hx]; exact h)).symm

theorem thread_at_infinity (x : Limit o) (hx : index o x = infinity) :
    thread o infinity o = x := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  apply Prod.ext
  · exact ((stage_index o x n).trans hx).symm
  · exact ((x.val n).property (by rw [stage_index, hx]; exact id)).symm

/-- The entire `k`-th component in the inverse limit. -/
def component (k : ℕ) : Set (Limit o) := index o ⁻¹' {pt k}

section Components
variable [TopologicalSpace Y]

/-- Universal property of the topological inverse limit. -/
theorem lift_unique {Z : Type*} [TopologicalSpace Z]
    (p : ∀ n, Z → Stage o n) (hc : ∀ n, Continuous (p n))
    (hcompat : ∀ m n (h : m ≤ n) z, down o h (p n z) = p m z) :
    ∃! g : Z → Limit o, Continuous g ∧ ∀ z n, (g z).val n = p n z := by
  let f : Z → Limit o := fun z => ⟨fun n => p n z, fun m n h => hcompat m n h z⟩
  have hf : Continuous f := (continuous_pi hc).subtype_mk _
  refine ⟨f, ⟨hf, fun _ _ => rfl⟩, ?_⟩
  intro g hg
  exact funext fun z => Subtype.ext (funext (hg.2 z))

theorem continuous_projection (n : ℕ) : Continuous (fun x : Limit o => x.val n) :=
  (continuous_apply _).comp continuous_subtypeVal

omit [TopologicalSpace Y] in
/-- All stages sit over the same base. -/
theorem projection_over_base (n : ℕ) (x : Limit o) :
    (x.val n).val.1 = (x.val 0).val.1 := stage_index o x n

theorem continuous_index : Continuous (index o) :=
  continuous_fst.comp (continuous_subtypeVal.comp ((continuous_apply 0).comp continuous_subtypeVal))

theorem component_clopen (k : ℕ) : IsClopen (component o k) :=
  (point_clopen k).preimage (continuous_index o)

theorem continuous_thread (s : Base) : Continuous (thread o s) :=
  (continuous_pi fun n =>
    (continuous_collapse o n).comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The full clopen component really is a copy of `Y`. -/
def componentHomeo (k : ℕ) : component o k ≃ₜ Y where
  toFun x := (x.val.val (k+1)).val.2
  invFun y := ⟨thread o (pt k) y, rfl⟩
  left_inv x := Subtype.ext (thread_at_component o x.val x.property)
  right_inv _ := ite_eq_left (show active (k+1) (pt k) from Nat.lt_succ_self k)
  continuous_toFun := continuous_snd.comp (continuous_subtypeVal.comp
    ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal)))
  continuous_invFun := (continuous_thread o _).subtype_mk _


/-- Arbitrary choices of points in successive components converge to infinity.
No separation or compactness condition on `Y` is needed. -/
theorem tendsto_threads (y : ℕ → Y) :
    Tendsto (fun k => thread o (pt k) (y k)) atTop (𝓝 (thread o infinity o)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_subtype_rng.mpr
  exact (point_limit.prodMk_nhds (tendsto_const_nhds (x := o))).congr' <|
    (eventually_ge_atTop n).mono fun k hk => by
      change (pt k, o) = (pt k, if active n (pt k) then y k else o)
      rw [ite_eq_right (show ¬active n (pt k) from Nat.not_lt.mpr hk)]

/-- A neighbourhood of infinity contains every point of every sufficiently late
component, simultaneously. -/
theorem eventually_whole_components {U : Set (Limit o)}
    (hU : U ∈ 𝓝 (thread o infinity o)) :
    ∀ᶠ k in atTop, component o k ⊆ U := by
  classical
  have hy : ∀ k, ∃ y : Y, thread o (pt k) y ∈ U → component o k ⊆ U := by
    intro k
    by_cases h : component o k ⊆ U
    · exact ⟨o, fun _ => h⟩
    · obtain ⟨x, hx, hn⟩ := Set.not_subset.mp h
      exact ⟨(x.val (k+1)).val.2, fun hm =>
        (hn ((thread_at_component o x hx) ▸ hm)).elim⟩
  choose y hy using hy
  exact ((tendsto_threads o y).eventually hU).mono hy

/-- The clopen-neighbourhood argument works for any candidate giving the
required homeomorphism to the topological inverse limit. It isolates the
geometric inputs, namely local affinoidness, stability of affinoidness under
clopen restrictions and nonaffinoidness of the restricted constant towers. -/
theorem no_clopen_stable_atlas {Z : Type*} [TopologicalSpace Z]
    (e : Z ≃ₜ Limit o) (admissible : Set Z → Prop)
    (hcl : ∀ U V, admissible U → IsClopen V → V ⊆ U → admissible V)
    (hbad : ∀ k, ¬admissible (e ⁻¹' component o k)) :
    ¬∀ z, ∃ U ∈ 𝓝 z, admissible U := by
  intro hall
  obtain ⟨U, hU, ha⟩ := hall (e.symm (thread o infinity o))
  obtain ⟨k, hk⟩ := (eventually_whole_components o
    (e.symm.continuous.continuousAt.preimage_mem_nhds hU)).exists
  apply hbad k
  refine hcl U _ ha ((component_clopen o k).preimage e.continuous) ?_
  intro x hx
  have hum : e.symm (e x) ∈ U := hk hx
  simpa using hum

/-- A chart at a finite stage cannot contain an entire active copy of `Y`
if the chart is affinoid, its clopen subspaces are affinoid and `Y` is not.
This definition specifies just that restriction on the underlying subset. -/
def OmitsFullCopies (n : ℕ) (V : Set (Stage o n)) : Prop :=
  ∀ k < n, ¬ ∀ y : Y, collapse o n (pt k, y) ∈ V

/-- The omission criterion follows from the clopen restriction property
at the finite stage and the nonaffinoidness of its active components. -/
theorem omits_of_clopen_stability (n : ℕ) (admissible : Set (Stage o n) → Prop)
    (hcl : ∀ U V, admissible U → IsClopen V → V ⊆ U → admissible V)
    (hbad : ∀ k < n, ¬admissible {x | x.val.1 = pt k})
    {V : Set (Stage o n)} (hv : admissible V) :
    OmitsFullCopies o n V := by
  intro k hk hall
  apply hbad k hk
  apply hcl V _ hv (stage_fibre_clopen o n k)
  intro x hx
  have he : (pt k, x.val.2) = x.val := Prod.ext (Eq.symm hx) rfl
  exact (show collapse o n (pt k, x.val.2) = x from
    (congrArg (collapse o n) he).trans (collapse_val o n x)) ▸ hall x.val.2

/-- The image of any fixed neighbourhood of infinity can lie in such charts
at only boundedly many levels. -/
theorem bounded_factorisation_levels {U : Set (Limit o)} (hU : U ∈ 𝓝 (thread o infinity o)) :
    ∃ N, ∀ n (V : Set (Stage o n)), OmitsFullCopies o n V →
      (∀ x ∈ U, x.val n ∈ V) → n ≤ N := by
  obtain ⟨N, hN⟩ := (eventually_whole_components o hU).exists
  refine ⟨N, ?_⟩
  intro n V hV hUV
  by_contra! h
  exact hV N h (fun y => hUV (thread o (pt N) y) (hN rfl))

end Components

/-- A finite-stage section pulled back to the indicated chart is constant on
fibres of the projection. The chart at that stage is allowed to vary with
the section. `value` can for instance record the values at field-valued
points, using a common target field. -/
def FromStage {U : Set (Limit o)} {K : Type*} (value : U → K) : Prop :=
  ∃ (n : ℕ) (V : Set (Stage o n)), OmitsFullCopies o n V ∧
    (∀ x ∈ U, x.val n ∈ V) ∧ ∀ x y : U, x.val.val n = y.val.val n → value x = value y

/-- The argument can be run with just two distinguished points of the
component. For instance one can evaluate only at two rational poles, so
all the evaluations have the same Hausdorff target field. -/
theorem indistinguishable_poles [TopologicalSpace Y]
    {U : Set (Limit o)} (hU : U ∈ 𝓝 (thread o infinity o))
    (v w : Y) (hne : v ≠ w) :
    ∃ k, component o k ⊆ U ∧ thread o (pt k) v ≠ thread o (pt k) w ∧
      ∀ n (V : Set (Stage o n)), OmitsFullCopies o n V →
        (∀ x ∈ U, x.val n ∈ V) →
          (thread o (pt k) v).val n = (thread o (pt k) w).val n := by
  obtain ⟨N, hN⟩ := bounded_factorisation_levels o hU
  obtain ⟨k, hk, hku⟩ := ((eventually_ge_atTop N).and
    (eventually_whole_components o hU)).exists
  refine ⟨k, hku, ?_, ?_⟩
  · intro e
    have he := congrArg (fun x : Limit o => (x.val (k+1)).val.2) e
    change (if active (k+1) (pt k) then v else o) =
      (if active (k+1) (pt k) then w else o) at he
    simp only [ite_eq_left (show active (k+1) (pt k) from Nat.lt_succ_self k)] at he
    exact hne he
  · intro n V hV hUV
    have h : ¬active n (pt k) := Nat.not_lt.mpr ((hN n V hV hUV).trans hk)
    exact Subtype.ext (by simp [thread, collapse, h])

/-- If a neighbourhood of infinity has two distinguishable evaluations on
every sufficiently late component, finite-stage sections cannot be dense.
The proof works in any topology making the evaluations continuous. -/
theorem not_dense_of_separation [TopologicalSpace Y] [Nontrivial Y]
    {U : Set (Limit o)} (hU : U ∈ 𝓝 (thread o infinity o))
    {R K : Type*} [TopologicalSpace R] [TopologicalSpace K] [T2Space K]
    (ev : R → U → K) (hc : ∀ x, Continuous (fun a => ev a x))
    (hsep : ∀ x y : U, x ≠ y → ∃ a, ev a x ≠ ev a y) :
    ¬ Dense {a : R | FromStage o (ev a)} := by
  intro hd
  obtain ⟨v, w, hvw⟩ := exists_pair_ne Y
  obtain ⟨k, hk, hne, hproj⟩ := indistinguishable_poles o hU v w hvw
  let f : Y → U := fun y => ⟨thread o (pt k) y, hk rfl⟩
  obtain ⟨a, ha⟩ := hsep (f v) (f w) (fun h => hne (congrArg Subtype.val h))
  apply ha
  refine congrFun (Continuous.ext_on hd (hc (f v)) (hc (f w)) ?_) a
  rintro b ⟨n, V, hV, hUV, hb⟩
  exact hb (f v) (f w) (hproj n V hV hUV)

/-- A version of the density obstruction requiring only evaluations at
two marked points in each late copy. `R` is the prospective chart's
section space, `D` is the image of finite-stage sections, and `ev` is
defined only for the endpoint pairs belonging to the chart. -/
theorem not_dense_at_poles [TopologicalSpace Y]
    {U : Set (Limit o)} (hU : U ∈ 𝓝 (thread o infinity o))
    (v w : Y) (hne : v ≠ w)
    {R K : Type*} [TopologicalSpace R] [TopologicalSpace K] [T2Space K]
    (D : Set R)
    (ev : ∀ k, component o k ⊆ U → Bool → R → K)
    (hc : ∀ k h b, Continuous (ev k h b))
    (hsep : ∀ k h, ev k h true ≠ ev k h false)
    (hfact : ∀ a ∈ D, ∃ (n : ℕ) (V : Set (Stage o n)), OmitsFullCopies o n V ∧
      (∀ x ∈ U, x.val n ∈ V) ∧ ∀ k h,
        (thread o (pt k) v).val n = (thread o (pt k) w).val n →
          ev k h true a = ev k h false a) :
    ¬ Dense D := by
  intro hd
  obtain ⟨k, hk, _, hproj⟩ := indistinguishable_poles o hU v w hne
  apply hsep k hk
  apply Continuous.ext_on hd (hc k hk true) (hc k hk false)
  intro a ha
  obtain ⟨n, V, hV, hUV, he⟩ := hfact a ha
  exact he k hk (hproj n V hV hUV)

end LocalPerfectoid.ScottishBook.Tower
