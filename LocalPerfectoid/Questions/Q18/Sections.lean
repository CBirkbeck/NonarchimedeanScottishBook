module

public import LocalPerfectoid.Questions.Q18.FibreSite
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Sections as equivariant families of germs -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.FibreSite

open CategoryTheory Limits Opposite

variable {C : Type 1} [Category.{0} C] (F : C ⥤ FintypeCat.{0})

/-- Simultaneously lift two specified points to a transitive cover. -/
def TransitiveLifts : Prop :=
  ∀ (U V : C) (u : F.obj U) (v : F.obj V), ∃ (T : C) (p : T ⟶ U) (q : T ⟶ V) (t : F.obj T),
    F.map p t = u ∧ F.map q t = v ∧ ∀ y : F.obj T, ∃ g : Aut F, g.asIso.hom.app T t = y

variable [HasFiniteLimits C] [PreservesFiniteLimits F] [EssentiallySmall.{0} C]
    (L : Sheaf (topology F) AddCommGrpCat.{0}) {U V : C}

omit [HasFiniteLimits C] [PreservesFiniteLimits F] [EssentiallySmall.{0} C] in
theorem sheaf : Presieve.IsSheaf (topology F) (L.obj ⋙ forget _) :=
  Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft L.obj (forget _).coreprW)
    (L.property (forget _).coreprX)

theorem restrict_germ (f : V ⟶ U) (v : F.obj V) (z : L.obj.obj (op U)) :
    germ F L.obj V v (L.obj.map f.op z) = germ F L.obj U (F.map f v) z :=
  (point F).toPresheafFiber_w_apply f v L.obj z

theorem sections_ext {a b : L.obj.obj (op U)}
    (h : ∀ u, germ F L.obj U u a = germ F L.obj U u b) : a = b := by
  choose T p t ht hab using fun u ↦
    ((point F).toPresheafFiber_eq_iff' (P := L.obj) U u a b).mp (h u)
  have hR : Sieve.ofArrows T p ∈ topology F U :=
    (covers F _).mpr fun u ↦ ⟨T u, p u, Sieve.ofArrows_mk _ _ u, t u, ht u⟩
  exact ((sheaf F L).isSheafFor _ hR).isSeparatedFor.ext fun _ _ ⟨u⟩ ↦ hab u

/-- Any equivariant assignment of germs to a finite fibre is realized by a
unique section. -/
theorem realize_sections (hF : TransitiveLifts F) (w : F.obj U → Fibre F L)
    (hw : ∀ g : Aut F, ∀ u, w (g.asIso.hom.app U u) = transport F L.obj g (w u)) :
    ∃! a : L.obj.obj (op U), ∀ u, germ F L.obj U u a = w u := by
  choose V v b hb using
    fun u ↦ (point F).toPresheafFiber_jointly_surjective (P := L.obj) (w u)
  choose T p q t hp hq ht using fun u ↦ hF U (V u) u (v u)
  let a (u) := L.obj.map (q u).op (b u)
  have ha (u) (s : F.obj (T u)) : germ F L.obj (T u) s (a u) = w (F.map (p u) s) := by
    obtain ⟨g, rfl⟩ := ht u s
    have he : F.map (p u) (g.asIso.hom.app (T u) (t u)) =
        g.asIso.hom.app U (F.map (p u) (t u)) :=
      (ConcreteCategory.congr_hom (g.asIso.hom.naturality (p u)) (t u)).symm
    rw [he, hw, ← transport_germ, hp]
    apply congrArg
    exact (restrict_germ F L (q u) (t u) (b u)).trans (by rw [hq]; exact hb u)
  have hR : Sieve.ofArrows T p ∈ topology F U :=
    (covers F _).mpr fun u ↦ ⟨T u, p u, Sieve.ofArrows_mk _ _ u, t u, hp u⟩
  obtain ⟨z, hz, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
    ((sheaf F L).isSheafFor _ hR) a fun i j W gi gj h ↦ by
      apply sections_ext F L
      intro s
      change germ F L.obj W s (L.obj.map gi.op (a i)) = germ F L.obj W s (L.obj.map gj.op (a j))
      rw [restrict_germ F L gi, restrict_germ F L gj, ha, ha]
      apply congrArg w
      simpa only [F.map_comp, FintypeCat.comp_apply] using
        (ConcreteCategory.congr_hom (congrArg F.map h) s)
  have hz' (u) : germ F L.obj U u z = w u := by
    have e : L.obj.map (p u).op z = a u := hz u
    calc
      _ = germ F L.obj U (F.map (p u) (t u)) z := by rw [hp]
      _ = _ := by rw [← restrict_germ F L (p u), e, ha, hp]
  exact ⟨z, hz', fun y hy ↦ sections_ext F L fun u ↦ (hy u).trans (hz' u).symm⟩

end ScottishEighteen.FibreSite
end
