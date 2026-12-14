module

public import LocalPerfectoid.Questions.Q16.SixteenSpace

@[expose] public section

open Set Topology OnePoint
namespace ScottishSixteen

noncomputable section
attribute [local instance] t2_A t2_P separated_A separated_P
variable (k : ℕ → ℕ)

/-!
# The test equivalence relations for Problem 16

The topology of the arrow space matters. Assign a discrete coordinate
to the arrow from x to the other member of its orbit. This coordinate
is zero on a compact part of the relation, and n + 1 on the finitely
many exceptional arrows in row n. Each separate row still gives a
continuous family of arrows.
-/

/-- The discrete coordinate of the arrow from x to its translate. -/
def index (x : A) : ℕ :=
  x.elim 0 fun z ↦ z.2.elim 0 fun y ↦ if y.1 < k z.1 then z.1 + 1 else 0

@[simp] theorem index_atom (n m : ℕ) (b : Bool) :
    index k (atom n m b) = if m < k n then n + 1 else 0 := rfl

@[simp] theorem index_flip (x : A) : index k (flip x) = index k x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨n,p⟩ := x
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y => rfl

theorem index_zero_of_fixed {x : A} (h : x = flip x) : index k x = 0 := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨n,p⟩ := x
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y =>
      obtain ⟨m,b⟩ := y
      change atom n m b = flip (atom n m b) at h
      rw [flip_atom] at h
      cases b <;> simp [atom, row] at h

theorem index_atom_of_ne_zero {x : A} (h : index k x ≠ 0) :
    ∃ n m b, x = atom n m b ∧ m < k n ∧ index k x = n + 1 := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe x =>
    obtain ⟨n,p⟩ := x
    induction p using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe y =>
      obtain ⟨m,b⟩ := y
      have hm : m < k n := by
        by_contra hn
        exact h ((index_atom k n m b).trans (ite_eq_right hn))
      exact ⟨n,m,b,rfl,hm,(index_atom k n m b).trans (ite_eq_left hm)⟩

theorem atom_isOpen (n m : ℕ) (b : Bool) : IsOpen ({atom n m b} : Set A) := by
  have ht : IsOpen ({OnePoint.some (m,b)} : Set P) := by
    simpa only [image_singleton] using OnePoint.isOpen_image_coe.mpr
      (isOpen_discrete ({(m,b)} : Set (ℕ × Bool)))
  have hu := (isOpen_discrete ({n} : Set ℕ)).prod ht
  simpa only [singleton_prod_singleton, image_singleton, atom, row] using
    OnePoint.isOpen_image_coe.mpr hu

theorem index_closed (j : ℕ) : IsClosed {x : A | index k x = j} := by
  cases j with
  | zero =>
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨n,m,b,rfl,-⟩ := index_atom_of_ne_zero k hx
    exact ⟨_,singleton_subset_iff.mpr hx,atom_isOpen n m b,rfl⟩
  | succ n =>
    apply Set.Finite.isClosed
    refine (((finite_Iio (k n)).prod (finite_univ : (univ : Set Bool).Finite)).image
      (fun z ↦ atom n z.1 z.2)).subset ?_
    intro x hx
    obtain ⟨n',m,b,rfl,hm,he⟩ := index_atom_of_ne_zero k
      (show index k x ≠ 0 from (show index k x = _ from hx) ▸ Nat.succ_ne_zero _)
    have hn := Nat.succ.inj (he.symm.trans hx)
    subst n'
    exact ⟨(m,b),⟨hm,trivial⟩,rfl⟩

/-- Each point admits an identity arrow and an arrow to its translate.
The two coincide exactly at fixed points. -/
def rel (x y : A) (i : ℕ) : Prop :=
  (y = x ∧ i = 0) ∨ (y = flip x ∧ i = index k x)

theorem rel_closed (i : ℕ) : IsClosed {p : A × A | rel k p.1 p.2 i} := by
  have hd : IsClosed {p : A × A | p.2 = p.1 ∧ i = 0} :=
    (isClosed_eq continuous_snd continuous_fst).inter
      (isClosed_eq (continuous_const (y := i)) (continuous_const (y := 0)))
  have he : IsClosed {p : A × A | i = index k p.1} := by
    simp_rw [eq_comm (a := i)]
    exact (index_closed k i).preimage continuous_fst
  exact hd.union ((isClosed_eq continuous_snd (flip.continuous.comp continuous_fst)).inter he)

/-- The actual arrow space with its subspace topology. -/
abbrev Arrow := {p : (A × A) × ℕ // rel k p.1.1 p.1.2 p.2}

theorem arrow_closed : IsClosed {p : (A × A) × ℕ | rel k p.1.1 p.1.2 p.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_prod_iff.mpr
  intro p i h
  refine ⟨_,{i},(rel_closed k i).isOpen_compl,isOpen_discrete _,h,rfl,?_⟩
  rintro ⟨q,j⟩ ⟨hq,hj⟩
  obtain rfl : j = i := hj
  exact hq

theorem locallyCompact_arrow : LocallyCompactSpace (Arrow k) :=
  by
    have : LocallyCompactSpace ℕ := ⟨fun x _ h ↦ ⟨{x}, mem_nhds_discrete.mpr rfl,
      singleton_subset_iff.mpr (mem_nhds_discrete.mp h), isCompact_singleton⟩⟩
    exact (arrow_closed k).isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem disconnected_arrow : TotallyDisconnectedSpace (Arrow k) := inferInstance

variable {k} {x y z : A} {i j : ℕ}

theorem rel_unique (a : rel k x y i) (b : rel k x y j) : i = j := by
  rcases a with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rcases b with ⟨g,rfl⟩ | ⟨g,rfl⟩
  · rfl
  · exact (index_zero_of_fixed k (h.symm.trans g)).symm
  · exact index_zero_of_fixed k (g.symm.trans h)
  · rfl

theorem rel_symm (a : rel k x y i) : rel k y x i := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨(flip_flip x).symm,(index_flip k x).symm⟩

def combine (i j : ℕ) := if i = 0 then j else if j = 0 then i else 0

theorem rel_comp (a : rel k x y i) (b : rel k y z j) : rel k x z (combine i j) := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact b
  rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,by by_cases h : index k x = 0 <;> simp [combine,h]⟩
  · exact Or.inl ⟨flip_flip x, by rw [index_flip]; by_cases h : index k x = 0 <;> simp [combine,h]⟩

def endpoints (a : Arrow k) : A × A := a.val.1

theorem endpoints_injective : Function.Injective (endpoints (k := k)) := by
  rintro ⟨⟨p,i⟩,h⟩ ⟨⟨q,j⟩,g⟩ he
  change p = q at he
  subst q
  exact Subtype.ext (Prod.ext rfl (rel_unique h g))

theorem endpoints_continuous : Continuous (endpoints (k := k)) :=
  continuous_subtypeVal.fst

def identity (k : ℕ → ℕ) (x : A) : Arrow k := ⟨((x,x),0),Or.inl ⟨rfl,rfl⟩⟩

theorem identity_continuous : Continuous (identity k) :=
  ((continuous_id.prodMk continuous_id).prodMk continuous_const).subtype_mk _

def reverseArrow (a : Arrow k) : Arrow k :=
  ⟨(a.val.1.swap,a.val.2),rel_symm a.property⟩

theorem reverse_continuous : Continuous (reverseArrow (k := k)) :=
  ((endpoints_continuous.snd.prodMk endpoints_continuous.fst).prodMk
    continuous_subtypeVal.snd).subtype_mk _

abbrev Pair (k : ℕ → ℕ) :=
  {p : Arrow k × Arrow k // (endpoints p.1).2 = (endpoints p.2).1}

def composeArrow (p : Pair k) : Arrow k :=
  ⟨(((endpoints p.val.1).1,(endpoints p.val.2).2),combine p.val.1.val.2 p.val.2.val.2),
    rel_comp p.val.1.property (by
      change rel k (endpoints p.val.1).2 _ _
      rw [p.property]
      exact p.val.2.property)⟩

theorem compose_continuous : Continuous (composeArrow (k := k)) := by
  have h : Continuous (fun p : ℕ × ℕ ↦ combine p.1 p.2) := continuous_of_discreteTopology
  have f : Continuous (fun p : Pair k ↦ p.val.1.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.fst)
  have g : Continuous (fun p : Pair k ↦ p.val.2.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.snd)
  exact ((f.fst.fst.prodMk g.fst.snd).prodMk (h.comp
    (f.snd.prodMk g.snd))).subtype_mk _

theorem index_row_continuous (k : ℕ → ℕ) (n : ℕ) :
    Continuous (fun p ↦ index k (row n p)) := by
  apply (OnePoint.continuous_iff_from_discrete _).mpr
  apply tendsto_const_nhds.congr'
  apply Filter.eventually_cofinite.mpr
  refine ((finite_Iio (k n)).prod (finite_univ : (univ : Set Bool).Finite)).subset ?_
  rintro ⟨m,b⟩ hm
  refine ⟨?_,trivial⟩
  by_contra hn
  exact hm ((index_atom k n m b).trans (ite_eq_right hn)).symm

def rowArrow (k : ℕ → ℕ) (n : ℕ) (p : P) : Arrow k :=
  ⟨((row n p,row n (flipP p)),index k (row n p)),Or.inr ⟨rfl,rfl⟩⟩

theorem rowArrow_continuous (n : ℕ) : Continuous (rowArrow k n) :=
  (((row_continuous n).prodMk ((row_continuous n).comp flipP.continuous)).prodMk
    (index_row_continuous k n)).subtype_mk _

end
end ScottishSixteen
