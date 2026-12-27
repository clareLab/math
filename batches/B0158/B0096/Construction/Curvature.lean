module

public import B0096.Construction.Finiteness
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace B0096

noncomputable section

open Pointwise PrecubicalSet

theorem list_prod_ofFn_eq_of_eq_one {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M) (j₀ : Fin n), (∀ j, j ≠ j₀ → f j = 1) → (List.ofFn f).prod = f j₀
  | 0, _, j₀, _ => j₀.elim0
  | n + 1, f, j₀, h => by
    rw [List.ofFn_succ, List.prod_cons]
    induction j₀ using Fin.cases with
    | zero =>
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero j)
    | succ j₁ =>
      rw [h 0 (Fin.succ_ne_zero j₁).symm, one_mul,
        list_prod_ofFn_eq_of_eq_one (fun j => f j.succ) j₁ fun j hj => h _ (by
          rwa [Ne, Fin.succ_inj])]

theorem list_prod_ofFn_eq_one {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M)
    (h : ∀ j, f j = 1) : (List.ofFn f).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact h j

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} {R : ℕ}

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem labelRank_lt_of_precedes {d d' : L.faces ⊕ Fin r} (h : LabelPrecedes L d d') :
    labelRank d' < labelRank d := by
  rcases d with s | i <;> rcases d' with s' | i'
  · exact Finset.card_lt_card h
  · exact Finset.card_pos.2 (L.isRelLowerSet_faces s.2).1
  · exact (h : False).elim
  · exact (h : False).elim

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem snd_cond_inl (b : Bool) (s : L.faces) :
    (cond b (cubeGenerator (r := r) L (Sum.inl s)) 1).2 = 1 := by
  cases b <;> rfl

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem snd_cond_inr (b : Bool) (i : Fin r) :
    (cond b (cubeGenerator L (Sum.inr i)) 1).2 = cond b (FreeGroup.of i) 1 := by
  cases b <;> rfl

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem snd_list_prod_ofFn {n : ℕ} (f : Fin n →
    RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r)) :
    (List.ofFn f).prod.2 = (List.ofFn fun j => (f j).2).prod := by
  have h := map_list_prod (MonoidHom.snd (RightAngledArtinGroup (subdivisionGraph L))
    (FreeGroup (Fin r))) (List.ofFn f)
  rw [List.map_ofFn] at h
  exact h

omit [DecidableEq V] in
theorem cubeComplex_label_germ {n : ℕ} (x : (cubeComplex r L R).cube (n + 1))
    (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    ((cubeComplex r L R).germ x ε i).1.1.2 0 = x.1.2 i :=
  edgeAt_cubicalCayleyComplex_label x ε i

omit [DecidableEq V] in
theorem cubeComplex_vertexAt {n : ℕ} (x : (cubeComplex r L R).cube n) (ε : Fin n → Bool) :
    ((cubeComplex r L R).vertexAt x ε).1.1 =
      x.1.1 * (List.ofFn fun j => cond (ε j) (cubeGenerator L (x.1.2 j)) 1).prod :=
  vertexAt_cubicalCayleyComplex x ε

omit [DecidableEq V] in
theorem cubeComplex_germVertex (g : (cubeComplex r L R).cube 1 × Bool) :
    ((cubeComplex r L R).germVertex g).1.1 = g.1.1.1 * cond g.2 (cubeGenerator L (g.1.1.2 0)) 1 :=
  rfl

omit [DecidableEq V] in
theorem cubeComplex_cube_zero_ext {u v : (cubeComplex r L R).cube 0} (h : u.1.1 = v.1.1) :
    u = v :=
  Subtype.ext (Prod.ext h (funext fun j => j.elim0))

omit [DecidableEq V] in
theorem cubeComplex_germ_ext {g h : (cubeComplex r L R).cube 1 × Bool}
    (hv : ((cubeComplex r L R).germVertex g).1.1 = ((cubeComplex r L R).germVertex h).1.1)
    (hl : g.1.1.2 0 = h.1.1.2 0) (hb : g.2 = h.2) : g = h := by
  obtain ⟨e, b⟩ := g
  obtain ⟨e', b'⟩ := h
  simp only at hl hb
  subst hb
  rw [cubeComplex_germVertex, cubeComplex_germVertex] at hv
  simp only at hv
  rw [hl, mul_left_inj] at hv
  refine Prod.ext (Subtype.ext (Prod.ext hv (funext fun j => ?_))) rfl
  rw [Fin.fin_one_eq_zero j]
  exact hl

omit [DecidableEq V] in
theorem cubeComplex_germ_injective {n : ℕ} (x : (cubeComplex r L R).cube (n + 1))
    (ε : Fin (n + 1) → Bool) : Function.Injective ((cubeComplex r L R).germ x ε) := by
  intro i j h
  have e := congrArg (fun g => g.1.1.2 0) h
  simp only [cubeComplex_label_germ] at e
  exact (strictAnti_labelRank x.2).injective (congrArg labelRank e)

omit [DecidableEq V] in
theorem cubeComplex_square_germs {g h : (cubeComplex r L R).cube 1 × Bool} (hgh : g ≠ h)
    (y : (cubeComplex r L R).cube 2) (δ : Fin 2 → Bool)
    (hy : Set.range ((cubeComplex r L R).germ y δ) = {g, h}) :
    ((cubeComplex r L R).germ y δ 0 = g ∧ (cubeComplex r L R).germ y δ 1 = h) ∨
      ((cubeComplex r L R).germ y δ 0 = h ∧ (cubeComplex r L R).germ y δ 1 = g) := by
  obtain ⟨i, hi⟩ : g ∈ Set.range ((cubeComplex r L R).germ y δ) := by
    rw [hy]; exact Set.mem_insert _ _
  obtain ⟨j, hj⟩ : h ∈ Set.range ((cubeComplex r L R).germ y δ) := by
    rw [hy]; exact Set.mem_insert_of_mem _ rfl
  have hij : i ≠ j := fun e => hgh (by rw [← hi, ← hj, e])
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨hi, hj⟩
  · exact Or.inr ⟨hj, hi⟩
  · exact absurd rfl hij

theorem cubeComplex_eq_of_range_germ {n m : ℕ} (x : (cubeComplex r L R).cube (n + 1))
    (y : (cubeComplex r L R).cube (m + 1)) (ε : Fin (n + 1) → Bool) (δ : Fin (m + 1) → Bool)
    (h : Set.range ((cubeComplex r L R).germ x ε) = Set.range ((cubeComplex r L R).germ y δ)) :
    (⟨n, (x, ε)⟩ : Σ k, (cubeComplex r L R).cube (k + 1) × (Fin (k + 1) → Bool)) =
      ⟨m, (y, δ)⟩ := by
  classical
  have hxy : ∀ i, ∃ j, (cubeComplex r L R).germ y δ j = (cubeComplex r L R).germ x ε i :=
    fun i => Set.mem_range.1 (h ▸ Set.mem_range_self i)
  have hyx : ∀ j, ∃ i, (cubeComplex r L R).germ x ε i = (cubeComplex r L R).germ y δ j :=
    fun j => Set.mem_range.1 (h.symm ▸ Set.mem_range_self j)
  have himg : Finset.univ.image x.1.2 = Finset.univ.image y.1.2 := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hxy i
      refine ⟨j, ?_⟩
      have := congrArg (fun g => g.1.1.2 0) hj
      simpa only [cubeComplex_label_germ] using this
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hyx j
      refine ⟨i, ?_⟩
      have := congrArg (fun g => g.1.1.2 0) hi
      simpa only [cubeComplex_label_germ] using this
  have hinjx := (strictAnti_labelRank x.2).injective
  have hinjy := (strictAnti_labelRank y.2).injective
  have hcx : (Finset.univ.image x.1.2).card = n + 1 := by
    rw [Finset.card_image_of_injective _ (Function.Injective.of_comp hinjx), Finset.card_univ,
      Fintype.card_fin]
  have hcy : (Finset.univ.image y.1.2).card = m + 1 := by
    rw [Finset.card_image_of_injective _ (Function.Injective.of_comp hinjy), Finset.card_univ,
      Fintype.card_fin]
  obtain rfl : n = m := by rw [himg] at hcx; omega
  let S := (Finset.univ.image x.1.2).image labelRank
  have hS : S.card = n + 1 := by
    rw [Finset.card_image_of_injOn, hcx]
    intro a ha b hb e
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact congrArg x.1.2 (hinjx e)
  have hfx := Finset.orderEmbOfFin_unique hS (f := (labelRank ∘ x.1.2) ∘ Fin.rev)
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (StrictAnti.comp (strictAnti_labelRank x.2) Fin.rev_strictAnti)
  have hfy := Finset.orderEmbOfFin_unique hS (f := (labelRank ∘ y.1.2) ∘ Fin.rev)
    (fun i => by
      simp only [S, himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (StrictAnti.comp (strictAnti_labelRank y.2) Fin.rev_strictAnti)
  have hrank : ∀ i, labelRank (x.1.2 i) = labelRank (y.1.2 i) := by
    intro i
    have := congrFun (hfx.trans hfy.symm) (Fin.rev i)
    simpa only [Function.comp_apply, Fin.rev_rev] using this
  have hκ : x.1.2 = y.1.2 := by
    funext i
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (show y.1.2 i ∈ Finset.univ.image x.1.2 by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hji : j = i := hinjx (show labelRank (x.1.2 j) = labelRank (x.1.2 i) by
      rw [hj, hrank])
    rw [← hj, hji]
  have hε : ε = δ := by
    funext i
    obtain ⟨j, hj⟩ := hxy i
    have hl := congrArg (fun g => g.1.1.2 0) hj
    simp only [cubeComplex_label_germ] at hl
    rw [← hκ] at hl
    have hji : j = i := hinjx (congrArg labelRank hl)
    subst hji
    exact (congrArg Prod.snd hj).symm
  subst hε
  have hv : ((cubeComplex r L R).vertexAt x ε).1.1 = ((cubeComplex r L R).vertexAt y ε).1.1 := by
    obtain ⟨j, hj⟩ := hxy 0
    rw [← (cubeComplex r L R).germVertex_germ x ε 0, ← hj,
      (cubeComplex r L R).germVertex_germ]
  rw [cubeComplex_vertexAt, cubeComplex_vertexAt, hκ, mul_left_inj] at hv
  have hxy' : x = y := Subtype.ext (Prod.ext hv hκ)
  subst hxy'
  rfl
omit [DecidableEq V] in
theorem cubeComplex_precedes_of_ne {g h : (cubeComplex r L R).cube 1 × Bool} (hgh : g ≠ h)
    (y : (cubeComplex r L R).cube 2) (δ : Fin 2 → Bool)
    (hy : Set.range ((cubeComplex r L R).germ y δ) = {g, h}) :
    LabelPrecedes L (g.1.1.2 0) (h.1.1.2 0) ∨ LabelPrecedes L (h.1.1.2 0) (g.1.1.2 0) := by
  have hadm := y.2.1 0 1 (by decide)
  rcases cubeComplex_square_germs hgh y δ hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    rw [← h0, ← h1, cubeComplex_label_germ, cubeComplex_label_germ]
    exact hadm
  · right
    rw [← h0, ← h1, cubeComplex_label_germ, cubeComplex_label_germ]
    exact hadm

omit [DecidableEq V] in
theorem cubeComplex_exists_cube (s : Finset ((cubeComplex r L R).cube 1 × Bool))
    (hs : s.Nonempty)
    (hv : ∀ g ∈ s, ∀ h ∈ s, (cubeComplex r L R).germVertex g = (cubeComplex r L R).germVertex h)
    (hne : ∀ g ∈ s, ∀ h ∈ s, g ≠ h →
      LabelPrecedes L (g.1.1.2 0) (h.1.1.2 0) ∨ LabelPrecedes L (h.1.1.2 0) (g.1.1.2 0))
    (htree : ∀ g ∈ s, ∀ h ∈ s, ∀ (t : L.faces) (i : Fin r), g.1.1.2 0 = Sum.inl t →
      h.1.1.2 0 = Sum.inr i →
        h.1.1.1.2 ∈ treeSet R t.1 ∧ h.1.1.1.2 * FreeGroup.of i ∈ treeSet R t.1) :
    ∃ (n : ℕ) (x : (cubeComplex r L R).cube (n + 1)) (ε : Fin (n + 1) → Bool),
      s.card = n + 1 ∧ Set.range ((cubeComplex r L R).germ x ε) = ↑s := by
  classical
  have hrk : ∀ g ∈ s, ∀ h ∈ s, labelRank (g.1.1.2 0) = labelRank (h.1.1.2 0) → g = h := by
    intro g hg h hh he
    by_contra hgh
    rcases hne g hg h hh hgh with hp | hp
    · have := labelRank_lt_of_precedes hp
      omega
    · have := labelRank_lt_of_precedes hp
      omega
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hs.card_pos; omega⟩
  let K := s.image fun g => labelRank (g.1.1.2 0)
  have hK : K.card = n + 1 := by
    rw [Finset.card_image_of_injOn (fun g hg h hh he => hrk g hg h hh he), hn]
  have hσ : ∀ j : Fin (n + 1), ∃ g ∈ s,
      labelRank (g.1.1.2 0) = K.orderEmbOfFin hK (Fin.rev j) := fun j =>
    Finset.mem_image.1 (K.orderEmbOfFin_mem hK (Fin.rev j))
  choose G hGs hGr using hσ
  let κ : Fin (n + 1) → L.faces ⊕ Fin r := fun j => (G j).1.1.2 0
  let ε : Fin (n + 1) → Bool := fun j => (G j).2
  have hanti : StrictAnti (labelRank ∘ κ) := fun j j' hjj => by
    simp only [Function.comp_apply, κ, hGr]
    exact (K.orderEmbOfFin hK).strictMono (Fin.rev_lt_rev.2 hjj)
  have hsurj : ∀ g ∈ s, ∃ j, G j = g := by
    intro g hg
    have hmem : labelRank (g.1.1.2 0) ∈ Set.range (K.orderEmbOfFin hK) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg)
    obtain ⟨k, hk⟩ := hmem
    refine ⟨Fin.rev k, hrk _ (hGs _) _ hg ?_⟩
    rw [hGr, Fin.rev_rev, hk]
  have hadm : ∀ j j' : Fin (n + 1), j < j' → LabelPrecedes L (κ j) (κ j') := by
    intro j j' hjj
    have hlt := hanti hjj
    simp only [Function.comp_apply] at hlt
    have hne' : G j ≠ G j' := fun e => by
      simp only [κ, e] at hlt
      omega
    rcases hne _ (hGs j) _ (hGs j') hne' with hp | hp
    · exact hp
    · have := labelRank_lt_of_precedes hp
      simp only [κ] at hlt
      omega
  have hinr : ∀ (j j' : Fin (n + 1)) (i i' : Fin r), κ j = Sum.inr i → κ j' = Sum.inr i' →
      j = j' := by
    intro j j' i i' hj hj'
    by_contra hjj
    rcases lt_or_gt_of_ne hjj with hlt | hlt
    · have := hadm j j' hlt
      rw [hj] at this
      exact (this : False)
    · have := hadm j' j hlt
      rw [hj'] at this
      exact (this : False)
  obtain ⟨g₀, hg₀⟩ := hs
  let q := ((cubeComplex r L R).germVertex g₀).1.1
  have hq : ∀ g ∈ s, ((cubeComplex r L R).germVertex g).1.1 = q := fun g hg =>
    congrArg (fun y => y.1.1) (hv g hg g₀ hg₀)
  let P := (List.ofFn fun j => cond (ε j) (cubeGenerator L (κ j)) 1).prod
  have hq2 : ∀ (j : Fin (n + 1)) (t : L.faces), κ j = Sum.inl t → q.2 ∈ treeSet R t.1 := by
    intro j t hj
    have h1 := (G j).1.2.2 0 t hj
    have h2 := hq _ (hGs j)
    rw [cubeComplex_germVertex] at h2
    rw [← h2]
    change ((G j).1.1.1 * cond (G j).2 (cubeGenerator L (κ j)) 1).2 ∈ _
    rw [hj, snd_mul_cond_inl]
    exact h1.1
  have hcube : IsComplexCube L R (n + 1) (q * P⁻¹) κ := by
    refine ⟨hadm, fun j t hj => ?_⟩
    have hP := snd_list_prod_ofFn (L := L) fun j => cond (ε j) (cubeGenerator L (κ j)) 1
    by_cases hvert : ∃ (jv : Fin (n + 1)) (i : Fin r), κ jv = Sum.inr i
    · obtain ⟨jv, i, hjv⟩ := hvert
      have hP2 : P.2 = cond (ε jv) (FreeGroup.of i) 1 := by
        rw [hP, list_prod_ofFn_eq_of_eq_one _ jv]
        · rw [hjv, snd_cond_inr]
        · intro j' hj'
          change (cond (ε j') (cubeGenerator L (κ j')) 1).2 = 1
          rcases hκ : κ j' with t' | i'
          · exact snd_cond_inl _ _
          · exact absurd (hinr _ _ _ _ hκ hjv) hj'
      have hqv : q.2 = (G jv).1.1.1.2 * cond (ε jv) (FreeGroup.of i) 1 := by
        have h2 := hq _ (hGs jv)
        rw [cubeComplex_germVertex] at h2
        rw [← h2]
        change ((G jv).1.1.1 * cond (ε jv) (cubeGenerator L (κ jv)) 1).2 = _
        rw [hjv, snd_mul_cond_inr]
      have hp2 : (q * P⁻¹).2 = (G jv).1.1.1.2 := by
        rw [Prod.snd_mul, Prod.snd_inv, hP2, hqv, mul_inv_cancel_right]
      obtain ⟨hT1, hT2⟩ := htree _ (hGs j) _ (hGs jv) t i hj hjv
      rw [hp2]
      refine ⟨hT1, fun j' i' hj' => ?_⟩
      obtain rfl := hinr _ _ _ _ hj' hjv
      rw [hjv, Sum.inr.injEq] at hj'
      subst hj'
      exact hT2
    · have hP2 : P.2 = 1 := by
        rw [hP]
        refine list_prod_ofFn_eq_one _ fun j' => ?_
        change (cond (ε j') (cubeGenerator L (κ j')) 1).2 = 1
        rcases hκ : κ j' with t' | i'
        · exact snd_cond_inl _ _
        · exact absurd ⟨j', i', hκ⟩ hvert
      have hp2 : (q * P⁻¹).2 = q.2 := by
        rw [Prod.snd_mul, Prod.snd_inv, hP2, inv_one, mul_one]
      rw [hp2]
      exact ⟨hq2 j t hj, fun j' i' hj' => absurd ⟨j', i', hj'⟩ hvert⟩
  let x : (cubeComplex r L R).cube (n + 1) := ⟨(q * P⁻¹, κ), hcube⟩
  have hgerm : ∀ j, (cubeComplex r L R).germ x ε j = G j := by
    intro j
    refine cubeComplex_germ_ext ?_ (cubeComplex_label_germ x ε j) rfl
    rw [(cubeComplex r L R).germVertex_germ, cubeComplex_vertexAt, hq _ (hGs j)]
    exact inv_mul_cancel_right q P
  refine ⟨n, x, ε, hn, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩
    rw [hgerm]
    exact hGs j
  · intro g hg
    obtain ⟨j, rfl⟩ := hsurj g hg
    exact ⟨j, hgerm j⟩

omit [DecidableEq V] in
theorem cubeComplex_flag (s : Finset ((cubeComplex r L R).cube 1 × Bool)) (hs : s.Nonempty)
    (hv : ∀ g ∈ s, ∀ h ∈ s, (cubeComplex r L R).germVertex g = (cubeComplex r L R).germVertex h)
    (hsq : ∀ g ∈ s, ∀ h ∈ s, g ≠ h → ∃ (y : (cubeComplex r L R).cube 2) (δ : Fin 2 → Bool),
      Set.range ((cubeComplex r L R).germ y δ) = {g, h}) :
    ∃ (n : ℕ) (x : (cubeComplex r L R).cube (n + 1)) (ε : Fin (n + 1) → Bool),
      Set.range ((cubeComplex r L R).germ x ε) = ↑s := by
  have hne : ∀ g ∈ s, ∀ h ∈ s, g ≠ h →
      LabelPrecedes L (g.1.1.2 0) (h.1.1.2 0) ∨ LabelPrecedes L (h.1.1.2 0) (g.1.1.2 0) :=
    fun g hg h hh hgh => by
      obtain ⟨y, δ, hy⟩ := hsq g hg h hh hgh
      exact cubeComplex_precedes_of_ne hgh y δ hy
  have htree : ∀ g ∈ s, ∀ h ∈ s, ∀ (t : L.faces) (i : Fin r), g.1.1.2 0 = Sum.inl t →
      h.1.1.2 0 = Sum.inr i →
        h.1.1.1.2 ∈ treeSet R t.1 ∧ h.1.1.1.2 * FreeGroup.of i ∈ treeSet R t.1 := by
    intro g hg h hh t i hgt hhi
    have hgh : g ≠ h := fun e => by
      rw [e, hhi] at hgt
      exact Sum.inr_ne_inl hgt
    obtain ⟨y, δ, hy⟩ := hsq g hg h hh hgh
    rcases cubeComplex_square_germs hgh y δ hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hy0 : y.1.2 0 = Sum.inl t := by
        rw [← cubeComplex_label_germ y δ 0, h0]
        exact hgt
      have hy1 : y.1.2 1 = Sum.inr i := by
        rw [← cubeComplex_label_germ y δ 1, h1]
        exact hhi
      have he : h.1 = (cubeComplex r L R).face 0 (δ 0) y := by
        rw [← h1]
        exact (cubeComplex r L R).edgeAt_succ_last y δ
      have h2 : h.1.1.1.2 = y.1.1.2 := by
        rw [he]
        change (y.1.1 * cond (δ 0) (cubeGenerator L (y.1.2 0)) 1).2 = _
        rw [hy0, snd_mul_cond_inl]
      obtain ⟨hT1, hT2⟩ := y.2.2 0 t hy0
      rw [h2]
      exact ⟨hT1, hT2 1 i hy1⟩
    · have hy0 : y.1.2 0 = Sum.inr i := by
        rw [← cubeComplex_label_germ y δ 0, h0]
        exact hhi
      have := y.2.1 0 1 (by decide)
      rw [hy0] at this
      exact (this : False).elim
  obtain ⟨n, x, ε, -, hx⟩ := cubeComplex_exists_cube s hs hv hne htree
  exact ⟨n, x, ε, hx⟩

theorem isNonpositivelyCurved_cubeComplex : (cubeComplex r L R).IsNonpositivelyCurved :=
  ⟨fun _ x ε => cubeComplex_germ_injective x ε,
    fun _ _ x y ε δ h => cubeComplex_eq_of_range_germ x y ε δ h,
    fun s hs hv hsq => cubeComplex_flag s hs hv hsq⟩

end

end B0096
