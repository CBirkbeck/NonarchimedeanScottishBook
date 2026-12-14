module

public import LocalPerfectoid.Shared.Blocks
public import LocalPerfectoid.Shared.Extended

/-! # The contractive degree-zero retraction of the finite sparse algebra -/

@[expose] public section

noncomputable section
namespace LocalPerfectoid.Sparse.Coords

variable {p : ℕ} {F : Type*} [NontriviallyNormedField F] (A : Coords F p)

/-- The relation given by dropping all terms of positive Z-degree.
Uniqueness of the output is a consequence of the Gauss estimate. -/
inductive Projects : F → F → Prop
  | zero : Projects 0 0
  | term (t : Term F) (h : A.allowed t) :
      Projects (A.value t) (if t.d = 0 then A.value t else 0)
  | add {x y u v : F} (h₁ : Projects x u) (h₂ : Projects y v) :
      Projects (x+y) (u+v)

variable {A} {x y u v : F}

theorem Projects.to_list (h : A.Projects x u) :
    ∃ l : List (Term F), (∀ t ∈ l, A.allowed t) ∧
      (l.map A.value).sum = x ∧ ((zeroPart l).map A.value).sum = u := by
  induction h with
  | zero => exact ⟨[], by simp [zeroPart]⟩
  | term t ht =>
    refine ⟨[t], by simpa using ht, by simp, ?_⟩
    by_cases hd : t.d = 0 <;> simp [hd, zeroPart]
  | add _ _ ha hb =>
    obtain ⟨l,hl,hx,hu⟩ := ha
    obtain ⟨s,hs,hy,hv⟩ := hb
    refine ⟨l ++ s, fun t ht => (List.mem_append.mp ht).elim (hl t) (hs t), ?_, ?_⟩
    · simp only [List.map_append, List.sum_append, hx, hy]
    · rw [show zeroPart (l ++ s) = zeroPart l ++ zeroPart s from List.filter_append _ _,
        List.map_append, List.sum_append, hu, hv]

theorem Projects.finite (h : A.Projects x u) : A.finite x := by
  obtain ⟨l,hl,hx,_⟩ := h.to_list
  exact ⟨l,hl,hx⟩

variable [Fact p.Prime]

theorem Projects.target (h : A.Projects x u) : u ∈ A.extended false := by
  induction h with
  | zero => exact (A.extended false).zero_mem
  | term t ht =>
    split
    · rename_i hd
      exact A.expansion_term false
        ⟨A.allowed_grid (Fact.out : p.Prime).two_le ht, Or.inl hd, fun _ => ht⟩
    · exact (A.extended false).zero_mem
  | add _ _ ha hb => exact (A.extended false).add_mem ha hb

theorem projects_self (h : x ∈ A.extended false) : A.Projects x x := by
  refine A.expansion_induction false (C := fun a => A.Projects a a)
    .zero (fun _ _ h k => h.add k) ?_ h
  intro t ht
  have hd := ht.2.1.resolve_right (by decide)
  simpa only [hd, ite_true] using Projects.term t (ht.2.2 hd)

private theorem projects_product (s t : Term F) (hs : A.allowed s) (ht : A.allowed t) :
    A.Projects (A.value s * A.value t)
      ((if s.d = 0 then A.value s else 0) * (if t.d = 0 then A.value t else 0)) := by
  let r : Term F := ⟨s.c*t.c, s.m+t.m, s.n+t.n, s.i+t.i, s.j+t.j, s.d+t.d⟩
  obtain ⟨_,hsm,hsn,hsi,hsj,hsd⟩ := A.allowed_grid (Fact.out : p.Prime).two_le hs
  obtain ⟨_,htm,htn,hti,htj,htd⟩ := A.allowed_grid (Fact.out : p.Prime).two_le ht
  have he : A.value r = A.value s * A.value t := by
    dsimp only [value, coeff, r]
    rw [A.P.add hsm htm, A.Q.add hsn htn, A.X.add hsi hti, A.Y.add hsj htj,
      A.Z.add hsd.inGrid htd.inGrid]
    ac_rfl
  have h := Projects.term (A := A) r ⟨A.K.mul_mem hs.1 ht.1, hs.2.add ht.2⟩
  simp only [he, show r.d = s.d + t.d from rfl, add_eq_zero_iff_of_nonneg
    hsd.nonnegative htd.nonnegative] at h
  by_cases ha : s.d = 0 <;> by_cases hb : t.d = 0 <;> simpa [ha, hb] using h

theorem Projects.mul (hx : A.Projects x u) (hy : A.Projects y v) : A.Projects (x*y) (u*v) := by
  induction hx with
  | zero => simpa using (Projects.zero (A := A))
  | term s hs =>
    induction hy with
    | zero => simpa using (Projects.zero (A := A))
    | term t ht => exact projects_product s t hs ht
    | add _ _ h₁ h₂ => rw [mul_add, mul_add]; exact h₁.add h₂
  | add _ _ h₁ h₂ => rw [add_mul, add_mul]; exact h₁.add h₂

theorem Projects.neg (h : A.Projects x u) : A.Projects (-x) (-u) := by
  have h₁ : A.Projects (-1) (-1) := projects_self
    ((A.extended false).neg_mem (A.extended false).one_mem)
  simpa only [neg_one_mul] using h₁.mul h

theorem Projects.sub (h : A.Projects x u) (k : A.Projects y v) : A.Projects (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

variable [IsUltrametricDist F]

theorem Projects.bound (h : A.Projects x u) (M : A.Model) : ‖u‖ ≤ ‖x‖ := by
  obtain ⟨l, hl, rfl, rfl⟩ := h.to_list
  exact A.norm_zeroPart M l fun t ht => A.allowed_grid (Fact.out : p.Prime).two_le (hl t ht)

theorem Projects.unique (h : A.Projects x u) (k : A.Projects x v) (M : A.Model) : u = v := by
  have hu := (h.sub k).bound M
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hu
  exact hu

omit [IsUltrametricDist F] in
theorem exists_projection (x : A.polynomials) :
    ∃ y : A.extended false, A.Projects (x : F) (y : F) := by
  have h : ∃ y : F, A.Projects (x:F) y := by
    refine A.finite_induction (C := fun a => ∃ y, A.Projects a y)
      ⟨0, .zero⟩ ?_ (fun t ht => ⟨_, .term t ht⟩) x.property
    rintro _ _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u+v, hu.add hv⟩
  obtain ⟨y, hy⟩ := h
  exact ⟨⟨y, hy.target⟩, hy⟩

variable (A) (M : A.Model)

/-- The degree-zero projection on the finite algebra, bundled as a ring map. -/
def retractZero : A.polynomials →+* A.extended false where
  toFun x := (exists_projection x).choose
  map_zero' := Subtype.ext (Projects.unique (exists_projection (A := A) 0).choose_spec .zero M)
  map_one' := Subtype.ext (Projects.unique (exists_projection (A := A) 1).choose_spec
    (projects_self (A.extended false).one_mem) M)
  map_add' x y := Subtype.ext (Projects.unique (exists_projection (x+y)).choose_spec
    ((exists_projection x).choose_spec.add (exists_projection y).choose_spec) M)
  map_mul' x y := Subtype.ext (Projects.unique (exists_projection (x*y)).choose_spec
    ((exists_projection x).choose_spec.mul (exists_projection y).choose_spec) M)

theorem retractZero_spec (x : A.polynomials) :
    A.Projects (x:F) (A.retractZero M x : F) :=
  (exists_projection x).choose_spec

theorem retractZero_fix (x : A.extended false) :
    A.retractZero M (Subring.inclusion A.zero_le x) = x :=
  Subtype.ext ((A.retractZero_spec M _).unique (projects_self x.property) M)

theorem continuous_retractZero : Continuous (A.retractZero M) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact ((A.retractZero_spec M x).sub (A.retractZero_spec M y)).bound M

end LocalPerfectoid.Sparse.Coords

