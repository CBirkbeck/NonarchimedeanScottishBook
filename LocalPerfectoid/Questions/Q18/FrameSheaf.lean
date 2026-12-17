module

public import LocalPerfectoid.Questions.Q18.Sections

/-! # Frames of a sheaf and equivariant families of matrices -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.FibreSite

open CategoryTheory Limits Opposite Frames Matrix

variable {C : Type 1} [Category.{0} C] (F : C ⥤ FintypeCat.{0})
    [HasFiniteLimits C] [PreservesFiniteLimits F] [EssentiallySmall.{0} C]

/-- Frames over U are tuples of sections forming a basis at each point
above the chosen geometric point. -/
def Frame (L : Sheaf (topology F) AddCommGrpCat.{0}) (p d n : ℕ) (U : C) :=
  {a : Fin d → L.obj.obj (op U) //
    ∀ u : F.obj U, ∃ e : Vectors p d n ≃+ Fibre F L,
      ∀ j, germ F L.obj U u (a j) = e (Pi.single j 1)}

variable {F} {p d n : ℕ} {U V : C} {L : Sheaf (topology F) AddCommGrpCat.{0}}

def restrictFrame (f : V ⟶ U) (a : Frame F L p d n U) : Frame F L p d n V := by
  refine ⟨fun j ↦ L.obj.map f.op (a.val j), fun v ↦ ?_⟩
  obtain ⟨e, he⟩ := a.property (F.map f v)
  exact ⟨e, fun j ↦ (restrict_germ F L f v _).trans (he j)⟩

variable [Fact p.Prime] {ρ : Aut F →* GL (Fin d) ℤ_[p]}

def Matrices (ρ : Aut F →* GL (Fin d) ℤ_[p]) (n : ℕ) (U : C) :=
  {w : F.obj U → BasisSet p d n //
    ∀ g : Aut F, ∀ u, w (g.asIso.hom.app U u) = reduce p d n (ρ g) * w u}

variable (hF : TransitiveLifts F) (e : Vectors p d n ≃+ Fibre F L)
    (he : ∀ g v, transport F L.obj g (e v) = e (act (reduce p d n (ρ g)) v))

omit [Fact p.Prime] in
theorem matrix_eq {M N : BasisSet p d n}
    (h : ∀ j, e (act M (Pi.single j 1)) = e (act N (Pi.single j 1))) : M = N :=
  Units.ext (Matrix.ext_of_mulVec_single fun j ↦ e.injective (h j))

include he hF in
theorem find_frame (w : Matrices ρ n U) :
    ∃ a : Frame F L p d n U, ∀ u j,
      germ F L.obj U u (a.val j) = e (act (w.val u) (Pi.single j 1)) := by
  have h (j : Fin d) (g : Aut F) (u : F.obj U) :
      e (act (w.val (g.asIso.hom.app U u)) (Pi.single j 1)) =
        transport F L.obj g (e (act (w.val u) (Pi.single j 1))) := by
    rw [he, w.property, act_mul]
  choose a ha using fun j ↦ (realize_sections F L hF
    (fun u : F.obj U ↦ e (act (w.val u) (Pi.single j 1))) (h j)).exists
  exact ⟨⟨a, fun u ↦ ⟨(act (w.val u)).trans e, fun j ↦ ha j u⟩⟩, fun u j ↦ ha j u⟩

include he in
theorem find_matrices (a : Frame F L p d n U) :
    ∃ w : Matrices ρ n U, ∀ u j,
      germ F L.obj U u (a.val j) = e (act (w.val u) (Pi.single j 1)) := by
  choose b hb using a.property
  choose m hm using fun u ↦ exists_act ((b u).trans e.symm)
  have h (u) (j) : germ F L.obj U u (a.val j) = e (act (m u) (Pi.single j 1)) := by
    rw [hb, ← hm]; exact (e.apply_symm_apply _).symm
  refine ⟨⟨m, fun g u ↦ matrix_eq e fun j ↦ ?_⟩, h⟩
  rw [← h, ← transport_germ, h, he, act_mul]

def frameEquiv (hF : TransitiveLifts F) (e : Vectors p d n ≃+ Fibre F L)
    (he : ∀ g v, transport F L.obj g (e v) = e (act (reduce p d n (ρ g)) v))
    (U : C) : Matrices ρ n U ≃ Frame F L p d n U where
  toFun w := (find_frame hF e he w).choose
  invFun a := (find_matrices e he a).choose
  left_inv w := Subtype.ext <| funext fun u ↦ matrix_eq e fun j ↦
    ((find_matrices e he _).choose_spec u j).symm.trans ((find_frame hF e he w).choose_spec u j)
  right_inv a := Subtype.ext <| funext fun j ↦ sections_ext F L fun u ↦
    ((find_frame hF e he _).choose_spec u j).trans ((find_matrices e he a).choose_spec u j).symm

theorem germ_frameEquiv (w : Matrices ρ n U) (u : F.obj U) (j : Fin d) :
    germ F L.obj U u ((frameEquiv hF e he U w).val j) =
      e (act (w.val u) (Pi.single j 1)) :=
  (find_frame hF e he w).choose_spec u j

theorem project_frameEquiv {K : Sheaf (topology F) AddCommGrpCat.{0}}
    (f : K ⟶ L) (b : Vectors p d (n + 1) ≃+ Fibre F K)
    (hb : ∀ g v, transport F K.obj g (b v) =
      b (act (reduce p d (n + 1) (ρ g)) v))
    (h : ∀ v, ontoMap F f (b v) = e (modMap p n ∘ v))
    (w : Matrices ρ (n + 1) U) (y : Matrices ρ n U)
    (hyw : ∀ u, y.val u = project p d n (n + 1) (Nat.le_succ _) (w.val u)) (j : Fin d) :
    (frameEquiv hF e he U y).val j =
      f.hom.app (op U) ((frameEquiv hF b hb U w).val j) := by
  apply sections_ext F L
  intro u
  have hn (z : K.obj.obj (op U)) :
      germ F L.obj U u (f.hom.app (op U) z) =
      ontoMap F f (germ F K.obj U u z) :=
    ((point F).toPresheafFiber_naturality_apply f.hom U u z).symm
  rw [hn, germ_frameEquiv, germ_frameEquiv, h, hyw]
  have hv : modMap p n ∘ (Pi.single j 1 : Vectors p d (n + 1)) = Pi.single j 1 := by
    funext i; simp [Pi.single_apply]
  have hM : modMap p n ∘ act (w.val u) (Pi.single j 1) =
      act (project p d n (n + 1) (Nat.le_succ _) (w.val u))
        (modMap p n ∘ Pi.single j 1) := act_cast _ _ _
  rw [hv] at hM
  exact congrArg e hM.symm

theorem restrict_frameEquiv (f : V ⟶ U) (w : Matrices ρ n U) (y : Matrices ρ n V)
    (hyw : ∀ v, y.val v = w.val (F.map f v)) :
    frameEquiv hF e he V y = restrictFrame f (frameEquiv hF e he U w) := by
  refine Subtype.ext (funext fun j ↦ sections_ext F L fun v ↦ ?_)
  change _ = germ F L.obj V v (L.obj.map f.op _)
  rw [restrict_germ, germ_frameEquiv, germ_frameEquiv, hyw]

end ScottishEighteen.FibreSite
end
