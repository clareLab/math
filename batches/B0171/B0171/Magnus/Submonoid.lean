module

public import B0171.Magnus.Pushforward
public import B0171.Magnus.Truncation
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace B0171

open B0096

noncomputable section

open LargeMonoidAlgebra

variable {W : Type*} [DecidableEq W] (Gr : SimpleGraph W)

def projectionSubmonoid : Submonoid (ProjectionMonoid Gr) :=
  Submonoid.closure (Set.range (projectionLetter Gr))

omit [DecidableEq W] in
theorem letterCount_mul (w : W) (m m' : ProjectionMonoid Gr) :
    letterCount Gr w (m * m') = letterCount Gr w m + letterCount Gr w m' := by
  simp [letterCount]

theorem letterCount_projectionLetter (w u : W) :
    letterCount Gr w (projectionLetter Gr u) = if u = w then 1 else 0 := by
  by_cases h : u = w
  · subst h
    simp [letterCount, projectionLetter, diagonalIndex]
  · simp [letterCount, projectionLetter, diagonalIndex, h, Ne.symm h]

theorem letterCount_prod (l : List W) (w : W) :
    letterCount Gr w ((l.map (projectionLetter Gr)).prod) = l.count w := by
  induction l with
  | nil => simp [letterCount]
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, letterCount_mul, ih, letterCount_projectionLetter,
      List.count_cons]
    by_cases h : u = w <;> simp [h, add_comm]

theorem toList_prod_apply (l : List W) (q : ProjectionIndex Gr) :
    ((l.map (projectionLetter Gr)).prod q).toList =
      l.filter (fun w => q.1.1 = w ∨ q.1.2 = w) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, FreeMonoid.toList_mul, ih, List.filter_cons]
    by_cases h : q.1.1 = w ∨ q.1.2 = w
    · simp [projectionLetter, h]
    · simp [projectionLetter, h]

theorem exists_list_of_mem_projectionSubmonoid {m : ProjectionMonoid Gr}
    (hm : m ∈ projectionSubmonoid Gr) : ∃ l : List W, (l.map (projectionLetter Gr)).prod = m := by
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨[w], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', by simp [List.prod_append]⟩

theorem prod_mem_projectionSubmonoid (l : List W) :
    (l.map (projectionLetter Gr)).prod ∈ projectionSubmonoid Gr :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨w, rfl⟩

theorem length_eq_of_prod_eq {l l' : List W}
    (h : (l.map (projectionLetter Gr)).prod = (l'.map (projectionLetter Gr)).prod) :
    l.length = l'.length :=
  (List.perm_iff_count.2 fun w => by rw [← letterCount_prod, h, letterCount_prod]).length_eq

def letterDegree (m : projectionSubmonoid Gr) : ℕ :=
  (exists_list_of_mem_projectionSubmonoid Gr m.2).choose.length

theorem letterDegree_eq {m : projectionSubmonoid Gr} {l : List W}
    (h : (l.map (projectionLetter Gr)).prod = m.1) : letterDegree Gr m = l.length :=
  length_eq_of_prod_eq Gr ((exists_list_of_mem_projectionSubmonoid Gr m.2).choose_spec.trans h.symm)

theorem letterDegree_mul (m m' : projectionSubmonoid Gr) :
    letterDegree Gr (m * m') = letterDegree Gr m + letterDegree Gr m' := by
  obtain ⟨l, hl⟩ := exists_list_of_mem_projectionSubmonoid Gr m.2
  obtain ⟨l', hl'⟩ := exists_list_of_mem_projectionSubmonoid Gr m'.2
  rw [letterDegree_eq Gr hl, letterDegree_eq Gr hl',
    letterDegree_eq Gr (l := l ++ l') (by simp [List.prod_append, hl, hl']), List.length_append]

def letterGenerator (w : W) : projectionSubmonoid Gr :=
  ⟨projectionLetter Gr w, Submonoid.subset_closure ⟨w, rfl⟩⟩

theorem letterDegree_letterGenerator (w : W) : letterDegree Gr (letterGenerator Gr w) = 1 :=
  letterDegree_eq Gr (l := [w]) (by simp [letterGenerator])

omit [DecidableEq W] in
theorem finite_setOf_list (s : Set W) (hs : s.Finite) (n : ℕ) :
    {l : List W | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  have := hs.to_subtype
  refine ((List.finite_length_le s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hs'⟩
  refine ⟨l.pmap Subtype.mk hs', ?_, ?_⟩
  · show (l.pmap Subtype.mk hs').length ≤ n
    rw [List.length_pmap]
    exact hl
  · rw [List.map_pmap]
    exact List.pmap_eq_self.2 fun _ _ => rfl

instance : HasFiniteFactorisations (projectionSubmonoid Gr) where
  finite_factorisations m := by
    obtain ⟨lm, hlm⟩ := exists_list_of_mem_projectionSubmonoid Gr m.2
    have hT := finite_setOf_list {x | x ∈ lm} (List.finite_toSet lm) (letterDegree Gr m)
    refine Set.Finite.of_finite_image (f := Prod.fst)
      ((hT.image fun l => (⟨(l.map (projectionLetter Gr)).prod,
        prod_mem_projectionSubmonoid Gr l⟩ : projectionSubmonoid Gr)).subset ?_) ?_
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      change a * b = m at hab
      obtain ⟨la, hla⟩ := exists_list_of_mem_projectionSubmonoid Gr a.2
      refine ⟨la, ⟨?_, fun x hx => ?_⟩, Subtype.ext hla⟩
      · have h := letterDegree_mul Gr a b
        rw [hab, letterDegree_eq Gr hla] at h
        omega
      · have h1 : 0 < letterCount Gr x a.1 := by
          rw [← hla, letterCount_prod]
          exact List.count_pos_iff.2 hx
        have h2 : letterCount Gr x m.1 = letterCount Gr x a.1 + letterCount Gr x b.1 := by
          rw [← letterCount_mul, ← hab]
          rfl
        have h3 : 0 < lm.count x := by
          rw [← letterCount_prod, hlm]
          omega
        exact List.count_pos_iff.1 h3
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
      change a * b = m at hab
      change a' * b' = m at hab'
      change a = a' at h
      subst h
      exact Prod.ext rfl (mul_left_cancel (hab.trans hab'.symm))

abbrev MagnusSeries : Type _ := LargeMonoidAlgebra ℤ (projectionSubmonoid Gr)

theorem hasOrderAtLeast_single_letterGenerator (w : W) :
    HasOrderAtLeast (letterDegree Gr)
      (single (letterGenerator Gr w) 1 : MagnusSeries Gr) 1 := by
  classical
  intro m hm
  rw [coeff_single]
  split_ifs with h
  · subst h
    rw [letterDegree_letterGenerator] at hm
    omega
  · rfl

def magnusSeriesUnit (w : W) : (MagnusSeries Gr)ˣ :=
  unitOfHasOrderAtLeast (letterDegree_mul Gr) _ (hasOrderAtLeast_single_letterGenerator Gr w)

theorem val_magnusSeriesUnit (w : W) :
    (magnusSeriesUnit Gr w : MagnusSeries Gr) = 1 + single (letterGenerator Gr w) 1 := rfl

theorem magnusSeriesUnit_commute {u v : W} (h : Gr.Adj u v) :
    Commute (magnusSeriesUnit Gr u) (magnusSeriesUnit Gr v) := by
  have hg : letterGenerator Gr u * letterGenerator Gr v =
      letterGenerator Gr v * letterGenerator Gr u :=
    Subtype.ext (projectionLetter_commute Gr h).eq
  have hab : Commute (single (letterGenerator Gr u) (1 : ℤ) : MagnusSeries Gr)
      (single (letterGenerator Gr v) 1) := by
    show _ * _ = _ * _
    rw [single_mul_single, single_mul_single, hg]
  have hc : Commute (magnusSeriesUnit Gr u : MagnusSeries Gr) (magnusSeriesUnit Gr v) := by
    rw [val_magnusSeriesUnit, val_magnusSeriesUnit]
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right hab)
  exact Units.ext (by simp only [Units.val_mul]; exact hc.eq)

def magnusHom : RightAngledArtinGroup Gr →* (MagnusSeries Gr)ˣ :=
  RightAngledArtinGroup.lift (magnusSeriesUnit Gr) fun _ _ h => magnusSeriesUnit_commute Gr h

theorem magnusHom_of (w : W) : magnusHom Gr (PresentedGroup.of w) = magnusSeriesUnit Gr w :=
  RightAngledArtinGroup.lift_of _ _ w

section Induced

variable (U : Set W)

open Classical in
def induceComponent (m : ProjectionMonoid (Gr.induce U)) (q : ProjectionIndex Gr) :
    FreeMonoid W :=
  if hx : q.1.1 ∈ U then
    if hy : q.1.2 ∈ U then
      FreeMonoid.map Subtype.val (m ⟨(⟨q.1.1, hx⟩, ⟨q.1.2, hy⟩), q.2.imp Subtype.ext id⟩)
    else FreeMonoid.map Subtype.val (m (diagonalIndex _ ⟨q.1.1, hx⟩))
  else if hy : q.1.2 ∈ U then FreeMonoid.map Subtype.val (m (diagonalIndex _ ⟨q.1.2, hy⟩))
  else 1

def induceProjectionHom : ProjectionMonoid (Gr.induce U) →* ProjectionMonoid Gr where
  toFun := induceComponent Gr U
  map_one' := by
    funext q
    unfold induceComponent
    split_ifs <;> simp
  map_mul' m m' := by
    funext q
    rw [Pi.mul_apply]
    unfold induceComponent
    split_ifs <;> simp

omit [DecidableEq W] in
theorem induceProjectionHom_apply (m : ProjectionMonoid (Gr.induce U)) (x y : U)
    (h : x = y ∨ ¬ (Gr.induce U).Adj x y) :
    induceProjectionHom Gr U m ⟨(x.1, y.1), h.imp (congrArg Subtype.val) id⟩ =
      FreeMonoid.map Subtype.val (m ⟨(x, y), h⟩) := by
  show induceComponent Gr U m _ = _
  rw [induceComponent, dite_eq_left x.2, dite_eq_left y.2]

omit [DecidableEq W] in
theorem induceProjectionHom_injective : Function.Injective (induceProjectionHom Gr U) := by
  intro m m' h
  funext q
  obtain ⟨⟨x, y⟩, hq⟩ := q
  have hq' : x = y ∨ ¬ (Gr.induce U).Adj x y := hq
  have h1 := congrFun h ⟨(x.1, y.1), hq'.imp (congrArg Subtype.val) id⟩
  rw [induceProjectionHom_apply Gr U m x y hq', induceProjectionHom_apply Gr U m' x y hq'] at h1
  have h2 := congrArg FreeMonoid.toList h1
  rw [FreeMonoid.toList_map, FreeMonoid.toList_map] at h2
  exact FreeMonoid.ext (List.map_injective_iff.2 Subtype.val_injective h2)

theorem induceProjectionHom_projectionLetter (u : U) :
    induceProjectionHom Gr U (projectionLetter (Gr.induce U) u) = projectionLetter Gr u.1 := by
  funext q
  obtain ⟨⟨x, y⟩, hq⟩ := q
  have hx : x ∉ U → x ≠ u.1 := fun h e => h (e ▸ u.2)
  have hy : y ∉ U → y ≠ u.1 := fun h e => h (e ▸ u.2)
  show induceComponent Gr U _ _ = _
  unfold induceComponent projectionLetter diagonalIndex
  dsimp only
  split_ifs <;> simp_all [Subtype.ext_iff]

theorem induceProjectionHom_mem (m : projectionSubmonoid (Gr.induce U)) :
    induceProjectionHom Gr U m.1 ∈ projectionSubmonoid Gr := by
  obtain ⟨l, hl⟩ := exists_list_of_mem_projectionSubmonoid _ m.2
  have hc : induceProjectionHom Gr U ∘ projectionLetter (Gr.induce U) =
      projectionLetter Gr ∘ Subtype.val :=
    funext (induceProjectionHom_projectionLetter Gr U)
  rw [← hl, map_list_prod, List.map_map, hc, ← List.map_map]
  exact prod_mem_projectionSubmonoid Gr _

def induceSubmonoidHom : projectionSubmonoid (Gr.induce U) →* projectionSubmonoid Gr :=
  ((induceProjectionHom Gr U).comp (projectionSubmonoid _).subtype).codRestrict _
    (induceProjectionHom_mem Gr U)

theorem induceSubmonoidHom_injective : Function.Injective (induceSubmonoidHom Gr U) :=
  fun _ _ h => Subtype.ext (induceProjectionHom_injective Gr U (congrArg Subtype.val h))

theorem induceSubmonoidHom_letterGenerator (u : U) :
    induceSubmonoidHom Gr U (letterGenerator _ u) = letterGenerator Gr u.1 :=
  Subtype.ext (induceProjectionHom_projectionLetter Gr U u)

theorem units_map_comp_magnusHom_induce :
    (Units.map (pushforwardRingHom (R := ℤ) (induceSubmonoidHom_injective Gr U)).toMonoidHom).comp
      (magnusHom (Gr.induce U)) = (magnusHom Gr).comp (RightAngledArtinGroup.inclusion U) := by
  refine RightAngledArtinGroup.hom_ext fun u => Units.ext ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, magnusHom_of,
    RightAngledArtinGroup.inclusion_of, magnusHom_of, Units.coe_map]
  change pushforwardRingHom _ (Units.val (magnusSeriesUnit (Gr.induce U) u)) =
    Units.val (magnusSeriesUnit Gr u.1)
  rw [val_magnusSeriesUnit, val_magnusSeriesUnit, map_add, map_one, pushforwardRingHom_apply,
    pushforward_single (induceSubmonoidHom_injective Gr U), induceSubmonoidHom_letterGenerator]

end Induced

section Finite

variable {W' : Type*} [DecidableEq W'] [Fintype W'] (Gr' : SimpleGraph W')

omit [Fintype W'] in
theorem subtype_projectionSubmonoid_injective :
    Function.Injective (projectionSubmonoid Gr').subtype :=
  Subtype.val_injective

theorem units_map_comp_magnusHom :
    (Units.map (pushforwardRingHom (R := ℤ)
      (subtype_projectionSubmonoid_injective Gr')).toMonoidHom).comp
      (magnusHom Gr') = magnusMap Gr' := by
  refine RightAngledArtinGroup.hom_ext fun u => Units.ext ?_
  rw [MonoidHom.comp_apply, magnusHom_of, magnusMap_of, Units.coe_map]
  change pushforwardRingHom _ (Units.val (magnusSeriesUnit Gr' u)) =
    Units.val (magnusUnit Gr' u)
  rw [val_magnusSeriesUnit, val_magnusUnit, map_add, map_one, pushforwardRingHom_apply,
    pushforward_single (subtype_projectionSubmonoid_injective Gr')]
  rfl

theorem magnusHom_injective_of_fintype : Function.Injective (magnusHom Gr') := by
  intro a b h
  apply magnusMap_injective Gr'
  rw [← units_map_comp_magnusHom, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

end Finite

theorem magnusHom_injective : Function.Injective (magnusHom Gr) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨U, hU⟩ := RightAngledArtinGroup.exists_finset_mem_range a
  obtain ⟨a', rfl⟩ := MonoidHom.mem_range.1 hU
  have : Fintype (U : Set W) := Fintype.ofFinset U fun _ => Iff.rfl
  have h1 : magnusHom (Gr.induce (U : Set W)) a' = 1 := by
    refine Units.map_injective (f := (pushforwardRingHom (R := ℤ)
      (induceSubmonoidHom_injective Gr (U : Set W))).toMonoidHom)
      (pushforward_injective (induceSubmonoidHom_injective Gr (U : Set W))) ?_
    rw [map_one, ← MonoidHom.comp_apply, units_map_comp_magnusHom_induce, MonoidHom.comp_apply,
      ha]
  rw [magnusHom_injective_of_fintype (Gr.induce (U : Set W)) (h1.trans (map_one _).symm),
    map_one]

end

end B0171
