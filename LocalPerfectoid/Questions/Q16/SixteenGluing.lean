module

public import LocalPerfectoid.Questions.Q16.SixteenSpace
public import Mathlib.Topology.QuasiSeparated

@[expose] public section
open Set Topology OnePoint

namespace ScottishSixteen
universe u v

noncomputable section
attribute [local instance] t2_A t2_P


/-!
# The space with an involution

Glue two copies of A along their punctured open subsets by the
involution flip. Interchange the copies without changing coordinates.
The underlying topological space is quasi-compact and fails to be
quasi-separated.
-/

theorem finite_flip {x : A} (h : x ≠ ∞) : flip x ≠ ∞ := by
  intro he
  exact h (flip.injective (he.trans (show ∞ = flip ∞ from rfl)))

def gluing : Setoid (Bool × A) where
  r a b := a = b ∨ (b.1 = !a.1 ∧ b.2 = flip a.2 ∧ a.2 ≠ ∞)
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨h,g,l⟩)
      · exact Or.inl rfl
      exact Or.inr ⟨by rw [h,Bool.not_not],by rw [g,flip_flip],g.symm ▸ finite_flip l⟩
    · rintro a b c (rfl | ⟨h,g,l⟩) hbc
      · exact hbc
      rcases hbc with rfl | ⟨h',g',-⟩
      · exact Or.inr ⟨h,g,l⟩
      exact Or.inl (Prod.ext (by rw [h',h,Bool.not_not]) (by rw [g',g,flip_flip]))

abbrev X := Quotient gluing

def chart (b : Bool) (x : A) : X := Quotient.mk gluing (b,x)

theorem chart_eq {a b : Bool} {x y : A} :
    chart a x = chart b y ↔ (a = b ∧ x = y) ∨ (b = !a ∧ y = flip x ∧ x ≠ ∞) := by
  rw [chart, chart, Quotient.eq]
  exact or_congr ⟨fun h ↦ Prod.mk.inj h, fun h ↦ Prod.ext h.1 h.2⟩ Iff.rfl

theorem chart_embedding (a : Bool) : IsOpenEmbedding (chart a) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  · intro x y h
    rcases chart_eq.mp h with h | h
    · exact h.2
    · exact ((Bool.not_eq_self a).mp h.1.symm).elim
  intro U hU
  change IsOpen ((Quotient.mk gluing) ⁻¹' (chart a '' U))
  apply isOpen_prod_iff.mpr
  rintro b y ⟨x,hx,hxy⟩
  rcases chart_eq.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl,h⟩
  · refine ⟨{a},U,isOpen_discrete _,hU,rfl,hx,?_⟩
    rintro ⟨c,z⟩ ⟨hc,hz⟩
    obtain rfl : c = a := hc
    exact ⟨z,hz,rfl⟩
  · refine ⟨{!a}, flip '' (U ∩ {∞}ᶜ),isOpen_discrete _,
      flip.isOpenMap _ (hU.inter OnePoint.isClosed_infty.isOpen_compl),rfl,
      ⟨x,⟨hx,h⟩,rfl⟩,?_⟩
    rintro ⟨c,z⟩ ⟨hc,t,⟨ht,ht'⟩,hz⟩
    exact ⟨t,ht, chart_eq.mpr (Or.inr ⟨hc,hz.symm,ht'⟩)⟩

def act : X → X :=
  Quotient.lift (fun a ↦ chart (!a.1) a.2) (by
    rintro a b (rfl | ⟨h,g,l⟩)
    · rfl
    exact chart_eq.mpr (Or.inr ⟨congrArg Bool.not h,g,l⟩))

@[simp] theorem act_chart (a : Bool) (x : A) : act (chart a x) = chart (!a) x := rfl

theorem act_continuous : Continuous act := by
  apply (isQuotientMap_quotient_mk' (s := gluing)).continuous_iff.mpr
  have h : Continuous (Bool.not : Bool → Bool) := continuous_of_discreteTopology
  exact continuous_quotient_mk'.comp ((h.comp continuous_fst).prodMk continuous_snd)

theorem act_involutive : Function.Involutive act := by
  intro z
  induction z using Quotient.inductionOn with
  | _ a =>
    change act (act (chart a.1 a.2)) = chart a.1 a.2
    rw [act_chart,act_chart,Bool.not_not]

theorem act_nontrivial : act (chart false ∞) ≠ chart false ∞ := by simp [chart_eq]

theorem compact : CompactSpace X := inferInstance

theorem chart_inter :
    range (chart false) ∩ range (chart true) =
      chart false '' range (OnePoint.some : ℕ × P → A) := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,y,h⟩
    have hx := (chart_eq.mp h.symm).resolve_left (by simp)
    exact ⟨x,OnePoint.ne_infty_iff_exists.mp hx.2.2,rfl⟩
  · rintro ⟨x,⟨p,rfl⟩,rfl⟩
    exact ⟨mem_range_self _,_,((chart_eq (a := false)).mpr
      (Or.inr ⟨rfl,rfl,OnePoint.coe_ne_infty p⟩)).symm⟩

theorem not_quasiSeparated : ¬ QuasiSeparatedSpace X := by
  intro h
  have hi := QuasiSeparatedSpace.inter_isCompact _ _
    (chart_embedding false).isOpen_range (isCompact_range (chart_embedding false).continuous)
    (chart_embedding true).isOpen_range (isCompact_range (chart_embedding true).continuous)
  rw [chart_inter] at hi
  have hc := (chart_embedding false).isEmbedding.isCompact_iff.mpr hi
  rw [← Set.image_univ] at hc
  have hj := OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr hc
  have : CompactSpace (ℕ × P) := isCompact_univ_iff.mp hj
  have hs : Function.Surjective (Prod.fst : ℕ × P → ℕ) := fun n ↦ ⟨(n,∞),rfl⟩
  have hh := isCompact_range (continuous_fst : Continuous (Prod.fst : ℕ × P → ℕ))
  rw [hs.range_eq] at hh
  exact Set.infinite_univ.not_finite (isCompact_iff_finite.mp hh)

theorem invariant_agrees_on_rows {Y : Type*} (g : X → Y) (h : ∀ z, g (act z) = g z)
    (n : ℕ) (p : P) : g (chart false (row n p)) = g (chart false (row n (flipP p))) := by
  have he : chart false (row n p) = chart true (row n (flipP p)) :=
    chart_eq.mpr (Or.inr ⟨rfl,rfl,OnePoint.coe_ne_infty _⟩)
  rw [he]
  exact h (chart false (row n (flipP p)))

end
end ScottishSixteen
