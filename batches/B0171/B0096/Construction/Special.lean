module

public import B0096.Construction.Curvature
public import B0096.Cubical.Special

@[expose] public section

namespace B0096

noncomputable section

open Pointwise PrecubicalSet

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L)
  (Γ' : Subgroup (FreeGroup (Fin r))) (R : ℕ)
  (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)

def cubeSmul {n : ℕ} (g : SemidirectGroup hL Γ') (x : (cubeComplex r L R).cube n) :
    (cubeComplex r L R).cube n :=
  ⟨(vertexSmul hL Γ' g x.1.1, labelSmul hL g.right ∘ x.1.2),
    isComplexCube_smul hL Γ' hfree g _ _ x.2⟩

def quotientComplex : PrecubicalSet :=
  @PrecubicalSet.quotient (cubeComplex r L R) (SemidirectGroup hL Γ') _
    (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree)

def quotientComplexMap : Hom (cubeComplex r L R) (quotientComplex hL Γ' R hfree) :=
  @PrecubicalSet.quotientMap (cubeComplex r L R) (SemidirectGroup hL Γ') _
    (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree)

theorem quotientComplexMap_surjective (n : ℕ) :
    Function.Surjective ((quotientComplexMap hL Γ' R hfree).app n) :=
  fun x => Quotient.exists_rep x

theorem quotientComplexMap_eq_iff {n : ℕ} (x y : (cubeComplex r L R).cube n) :
    (quotientComplexMap hL Γ' R hfree).app n x = (quotientComplexMap hL Γ' R hfree).app n y ↔
      ∃ g : SemidirectGroup hL Γ', cubeSmul hL Γ' R hfree g y = x := by
  let _ := cubeAction hL Γ' R hfree n
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
  · rintro ⟨g, rfl⟩
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩))

theorem face_cubeSmul {n : ℕ} (i : Fin (n + 1)) (b : Bool) (g : SemidirectGroup hL Γ')
    (x : (cubeComplex r L R).cube (n + 1)) :
    (cubeComplex r L R).face i b (cubeSmul hL Γ' R hfree g x) =
      cubeSmul hL Γ' R hfree g ((cubeComplex r L R).face i b x) :=
  isEquivariantFace_cubeComplex hL Γ' R hfree i b g x

theorem isNonpositivelyCurved_quotientComplex :
    (quotientComplex hL Γ' R hfree).IsNonpositivelyCurved :=
  isNonpositivelyCurved_of_isLocalIso
    (@isLocalIso_quotientMap (cubeComplex r L R) (SemidirectGroup hL Γ') _
      (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree)
      (cubeAction_free hL Γ' R hfree))
    (quotientComplexMap_surjective hL Γ' R hfree 0) isNonpositivelyCurved_cubeComplex

include hL in
theorem exists_card_le (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) :
    ∃ d : ℕ, ∀ s ∈ L.faces, s.card ≤ d + 1 := by
  let F : Set (Finset V) := ⋃ o : MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V,
    {s | s ∈ L.faces ∧ o.out ∈ s}
  have hF : F.Finite := Set.finite_iUnion fun o => hloc o.out
  refine ⟨hF.toFinset.sup Finset.card, fun s hs => ?_⟩
  obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces hs).1
  have hmem : (orbitCoordinate (Γ := FreeGroup (Fin r)) v)⁻¹ • s ∈ F := by
    refine Set.mem_iUnion.2 ⟨Quotient.mk _ v, hL _ s hs, ?_⟩
    rw [← inv_orbitCoordinate_smul v]
    exact Finset.smul_mem_smul_finset hv
  have := Finset.le_sup (f := Finset.card) (hF.mem_toFinset.2 hmem)
  rw [Finset.card_smul_finset] at this
  omega

theorem isCompact_quotientComplex
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Γ'.FiniteIndex] :
    (quotientComplex hL Γ' R hfree).IsCompact := by
  obtain ⟨d, hd⟩ := exists_card_le hL horb hloc
  exact @isCompact_quotient (cubeComplex r L R) (SemidirectGroup hL Γ') _
    (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree)
    (fun n => finite_orbits hL hfree horb hloc Γ' R n) ⟨d + 2, fun n hn => isEmpty_cube hd R n hn⟩

theorem hasDimension_quotientComplex (hr : 0 < r) (hR : 1 ≤ R) {d : ℕ}
    (hd : IsGreatest (Finset.card '' L.faces) (d + 1)) :
    (quotientComplex hL Γ' R hfree).HasDimension (d + 2) := by
  obtain ⟨s, hs, hcard⟩ := hd.1
  exact @hasDimension_quotient (cubeComplex r L R) (SemidirectGroup hL Γ') _
    (cubeAction hL Γ' R hfree) (isEquivariantFace_cubeComplex hL Γ' R hfree) _
    ⟨nonempty_cube_top hr hR hs hcard, fun n hn => isEmpty_cube (fun t ht => hd.2 ⟨t, ht, rfl⟩)
      R n hn⟩

variable {R} in
def edgeDatum (x : (cubeComplex r L R).cube 1) : L.faces ⊕ (FreeGroup (Fin r) × Fin r) :=
  Sum.elim Sum.inl (fun i => Sum.inr (x.1.1.2, i)) (x.1.2 0)

def datumSmul (γ : FreeGroup (Fin r)) :
    L.faces ⊕ (FreeGroup (Fin r) × Fin r) → L.faces ⊕ (FreeGroup (Fin r) × Fin r) :=
  Sum.map (fun s => ⟨γ • s.1, hL γ s.1 s.2⟩) fun q => (γ * q.1, q.2)

theorem datumSmul_one (d : L.faces ⊕ (FreeGroup (Fin r) × Fin r)) : datumSmul hL 1 d = d := by
  rcases d with s | q <;> simp [datumSmul]

theorem datumSmul_mul (γ δ : FreeGroup (Fin r)) (d : L.faces ⊕ (FreeGroup (Fin r) × Fin r)) :
    datumSmul hL (γ * δ) d = datumSmul hL γ (datumSmul hL δ d) := by
  rcases d with s | q <;> simp [datumSmul, mul_smul, mul_assoc]

def datumOrbit (d : L.faces ⊕ (FreeGroup (Fin r) × Fin r)) :
    Set (L.faces ⊕ (FreeGroup (Fin r) × Fin r)) :=
  Set.range fun γ : Γ' => datumSmul hL γ d

theorem datumOrbit_eq_iff {d d' : L.faces ⊕ (FreeGroup (Fin r) × Fin r)} :
    datumOrbit hL Γ' d = datumOrbit hL Γ' d' ↔ ∃ γ : Γ', datumSmul hL γ d' = d := by
  constructor
  · intro h
    have hd : d ∈ datumOrbit hL Γ' d := ⟨1, by simp [datumSmul_one]⟩
    rw [h] at hd
    exact hd
  · rintro ⟨γ, rfl⟩
    ext e
    constructor
    · rintro ⟨δ, rfl⟩
      exact ⟨δ * γ, by simp [datumSmul_mul]⟩
    · rintro ⟨δ, rfl⟩
      refine ⟨δ * γ⁻¹, ?_⟩
      change datumSmul hL ((δ * γ⁻¹ : Γ') : FreeGroup (Fin r)) (datumSmul hL γ d') = _
      rw [← datumSmul_mul]
      simp

theorem edgeDatum_cubeSmul (g : SemidirectGroup hL Γ') (x : (cubeComplex r L R).cube 1) :
    edgeDatum (cubeSmul hL Γ' R hfree g x) = datumSmul hL g.right (edgeDatum x) := by
  rcases hx : x.1.2 0 with s | i
  · simp [edgeDatum, cubeSmul, hx, labelSmul, datumSmul]
  · simp [edgeDatum, cubeSmul, hx, labelSmul, datumSmul, vertexSmul]

def edgeLabel : (quotientComplex hL Γ' R hfree).cube 1 →
    Set (L.faces ⊕ (FreeGroup (Fin r) × Fin r)) :=
  @Quotient.lift _ _ (@MulAction.orbitRel (SemidirectGroup hL Γ') ((cubeComplex r L R).cube 1) _
    (cubeAction hL Γ' R hfree 1)) (fun x => datumOrbit hL Γ' (edgeDatum x)) fun x y hxy => by
      let _ := cubeAction hL Γ' R hfree 1
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
      change datumOrbit hL Γ' (edgeDatum (cubeSmul hL Γ' R hfree g y)) = _
      rw [edgeDatum_cubeSmul]
      exact (datumOrbit_eq_iff hL Γ').2 ⟨g.right, rfl⟩

theorem edgeLabel_app (x : (cubeComplex r L R).cube 1) :
    edgeLabel hL Γ' R hfree ((quotientComplexMap hL Γ' R hfree).app 1 x) =
      datumOrbit hL Γ' (edgeDatum x) :=
  rfl

variable {R} in
omit [DecidableEq V] in
theorem edgeDatum_face_one (y : (cubeComplex r L R).cube 2) :
    edgeDatum ((cubeComplex r L R).face 1 false y) =
      Sum.elim Sum.inl (fun i => Sum.inr (y.1.1.2, i)) (y.1.2 0) := by
  change Sum.elim Sum.inl (fun i => Sum.inr ((y.1.1 * 1).2, i)) (y.1.2 ((1 : Fin 2).succAbove 0)) =
    _
  rw [mul_one]
  rfl

variable {R} in
omit [DecidableEq V] in
theorem edgeDatum_face_zero (y : (cubeComplex r L R).cube 2) :
    edgeDatum ((cubeComplex r L R).face 0 false y) =
      Sum.elim Sum.inl (fun i => Sum.inr (y.1.1.2, i)) (y.1.2 1) := by
  change Sum.elim Sum.inl (fun i => Sum.inr ((y.1.1 * 1).2, i)) (y.1.2 ((0 : Fin 2).succAbove 0)) =
    _
  rw [mul_one]
  rfl

variable {R} in
omit [DecidableEq V] in
theorem edgeDatum_face_false (y : (cubeComplex r L R).cube 2) (i : Fin 2) :
    edgeDatum ((cubeComplex r L R).face i false y) =
      edgeDatum ((cubeComplex r L R).face i true y) := by
  change Sum.elim Sum.inl
      (fun j => Sum.inr ((y.1.1 * cond false (cubeGenerator L (y.1.2 i)) 1).2, j))
      (y.1.2 (i.succAbove 0)) = Sum.elim Sum.inl
      (fun j => Sum.inr ((y.1.1 * cond true (cubeGenerator L (y.1.2 i)) 1).2, j))
      (y.1.2 (i.succAbove 0))
  rcases hk : y.1.2 (i.succAbove 0) with s | j
  · rfl
  · rcases hi : y.1.2 i with s | j'
    · simp only [Sum.elim_inr, snd_mul_cond_inl]
    · exact absurd (eq_of_inr_of_inr y.2 hi hk).symm (Fin.succAbove_ne i 0)

include hfree in
theorem inv_mul_mem_treeSet {γ t : FreeGroup (Fin r)} {s : Finset V}
    (h : t ∈ treeSet R (γ • s)) : γ⁻¹ * t ∈ treeSet R s :=
  (mul_mem_treeSet_iff hfree γ _ s).1 (by rwa [mul_inv_cancel_left])

variable {R₀ : ℕ} (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
    ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
  (hD : ∀ γ ∈ Γ', ∀ t : FreeGroup (Fin r), (t⁻¹ * (γ * t)).norm ≤ 2 * R + R₀ → γ = 1)

omit [DecidableEq V] in
include hR₀ hD in
theorem eq_of_mem_treeSet {s : Finset V} (hs : s ∈ L.faces) {γ₁ γ₂ : Γ'}
    {t : FreeGroup (Fin r)} (h₁ : (γ₁ : FreeGroup (Fin r))⁻¹ * t ∈ treeSet R s)
    (h₂ : (γ₂ : FreeGroup (Fin r))⁻¹ * t ∈ treeSet R s) : γ₁ = γ₂ := by
  have hn := norm_le_of_mem_treeSet hR₀ hs h₁ h₂
  have e : ((γ₁ : FreeGroup (Fin r))⁻¹ * t)⁻¹ * ((γ₂ : FreeGroup (Fin r))⁻¹ * t) =
      t⁻¹ * (((γ₁ * γ₂⁻¹ : Γ') : FreeGroup (Fin r)) * t) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [e] at hn
  exact mul_inv_eq_one.1 (OneMemClass.coe_eq_one.1 (hD _ (γ₁ * γ₂⁻¹).2 t hn))

include hfree hR₀ hD in
theorem cubeComplex_edge_eq {e f : (cubeComplex r L R).cube 1} {b : Bool}
    (hv : (cubeComplex r L R).face 0 b e = (cubeComplex r L R).face 0 b f) (γ : Γ')
    (hd : datumSmul hL γ (edgeDatum e) = edgeDatum f) : e = f := by
  have hv1 : e.1.1 * cond b (cubeGenerator L (e.1.2 0)) 1 =
      f.1.1 * cond b (cubeGenerator L (f.1.2 0)) 1 := congrArg (fun v => v.1.1) hv
  have hκ : f.1.2 0 = e.1.2 0 := by
    rcases hk : e.1.2 0 with s | i <;> rcases hk' : f.1.2 0 with s' | i' <;>
      simp only [edgeDatum, datumSmul, hk, hk', Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
        Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hd ⊢
    · have h2 : e.1.1.2 = f.1.1.2 := by
        have := congrArg Prod.snd hv1
        rwa [hk, hk', snd_mul_cond_inl, snd_mul_cond_inl] at this
      have ht : e.1.1.2 ∈ treeSet R s.1 := (e.2.2 0 s hk).1
      have ht' : f.1.1.2 ∈ treeSet R s'.1 := (f.2.2 0 s' hk').1
      rw [← hd, ← h2] at ht'
      have hγ := eq_of_mem_treeSet Γ' R hR₀ hD s.2 (γ₁ := 1) (γ₂ := γ)
        (by simpa using ht) (inv_mul_mem_treeSet R hfree ht')
      subst hγ
      rw [← hd]
      exact Subtype.ext (by simp)
    · exact hd.2.symm
  have hp : e.1.1 = f.1.1 := by
    rw [hκ] at hv1
    exact mul_right_cancel hv1
  exact Subtype.ext (Prod.ext hp (funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hκ.symm))

theorem pair_cases {α : Type*} [DecidableEq α] {a b : α} {P : α → α → Prop} (hab : P a b) :
    ∀ g ∈ ({a, b} : Finset α), ∀ h ∈ ({a, b} : Finset α), g ≠ h → P g h ∨ P h g := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro g (rfl | rfl) h (rfl | rfl) hgh
  · exact absurd rfl hgh
  · exact Or.inl hab
  · exact Or.inr hab
  · exact absurd rfl hgh

include hfree hR₀ hD in
theorem cubeComplex_exists_square {e f : (cubeComplex r L R).cube 1} {b c : Bool}
    (hv : (cubeComplex r L R).face 0 b e = (cubeComplex r L R).face 0 c f) (hne : (e, b) ≠ (f, c))
    (y : (cubeComplex r L R).cube 2) (γ₁ γ₂ : Γ')
    (h1 : datumSmul hL γ₁ (edgeDatum ((cubeComplex r L R).face 1 false y)) = edgeDatum e)
    (h2 : datumSmul hL γ₂ (edgeDatum ((cubeComplex r L R).face 0 false y)) = edgeDatum f) :
    ∃ (w : (cubeComplex r L R).cube 2) (ε : Fin 2 → Bool),
      Set.range ((cubeComplex r L R).germ w ε) = {(e, b), (f, c)} := by
  classical
  rw [edgeDatum_face_one] at h1
  rw [edgeDatum_face_zero] at h2
  have hadm := y.2.1 0 1 (by decide)
  have hz : e.1.1 * cond b (cubeGenerator L (e.1.2 0)) 1 =
      f.1.1 * cond c (cubeGenerator L (f.1.2 0)) 1 := congrArg (fun v => v.1.1) hv
  have hvp : ∀ g ∈ ({(e, b), (f, c)} : Finset _), ∀ h ∈ ({(e, b), (f, c)} : Finset _),
      (cubeComplex r L R).germVertex g = (cubeComplex r L R).germVertex h := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro g (rfl | rfl) h (rfl | rfl)
    · rfl
    · exact hv
    · exact hv.symm
    · rfl
  have finish : ∀ (w : (cubeComplex r L R).cube 2) (ε : Fin 2 → Bool),
      Set.range ((cubeComplex r L R).germ w ε) = ↑({(e, b), (f, c)} : Finset _) →
      Set.range ((cubeComplex r L R).germ w ε) = {(e, b), (f, c)} := fun w ε hw => by
    rw [hw, Finset.coe_pair]
  rcases hy0 : y.1.2 0 with s0 | i0
  swap
  · rw [hy0] at hadm
    exact (hadm : False).elim
  rw [hy0] at h1 hadm
  have he : e.1.2 0 = Sum.inl ⟨(γ₁ : FreeGroup (Fin r)) • s0.1, hL _ _ s0.2⟩ := by
    rcases hk : e.1.2 0 with s | i
    · simp only [edgeDatum, datumSmul, hk, Sum.elim_inl, Sum.map_inl, Sum.inl.injEq] at h1
      rw [h1]
    · simp only [edgeDatum, datumSmul, hk, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
        reduceCtorEq] at h1
  have hT₁ : (γ₁ : FreeGroup (Fin r))⁻¹ * e.1.1.2 ∈ treeSet R s0.1 :=
    inv_mul_mem_treeSet R hfree (e.2.2 0 _ he).1
  rcases hy1 : y.1.2 1 with s1 | i1
  · rw [hy1] at h2 hadm
    have hf : f.1.2 0 = Sum.inl ⟨(γ₂ : FreeGroup (Fin r)) • s1.1, hL _ _ s1.2⟩ := by
      rcases hk : f.1.2 0 with s | i
      · simp only [edgeDatum, datumSmul, hk, Sum.elim_inl, Sum.map_inl, Sum.inl.injEq] at h2
        rw [h2]
      · simp only [edgeDatum, datumSmul, hk, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
          reduceCtorEq] at h2
    have hef : e.1.1.2 = f.1.1.2 := by
      have := congrArg Prod.snd hz
      rwa [he, hf, snd_mul_cond_inl, snd_mul_cond_inl] at this
    have hT₂ : (γ₂ : FreeGroup (Fin r))⁻¹ * e.1.1.2 ∈ treeSet R s0.1 :=
      treeSet_mono (hadm : s1.1 ⊂ s0.1).subset
        (inv_mul_mem_treeSet R hfree (by rw [hef]; exact (f.2.2 0 _ hf).1))
    have hγ := eq_of_mem_treeSet Γ' R hR₀ hD s0.2 hT₁ hT₂
    obtain ⟨n, w, ε, hcard, hw⟩ := cubeComplex_exists_cube {(e, b), (f, c)}
      (Finset.insert_nonempty _ _) hvp
      (pair_cases (P := fun (g h : (cubeComplex r L R).cube 1 × Bool) =>
        LabelPrecedes L (g.1.1.2 0) (h.1.1.2 0)) (by
        change LabelPrecedes L (e.1.2 0) (f.1.2 0)
        rw [he, hf, ← hγ]
        change (γ₁ : FreeGroup (Fin r)) • s1.1 ⊂ (γ₁ : FreeGroup (Fin r)) • s0.1
        have h' := (hadm : s1.1 ⊂ s0.1)
        simp only [ssubset_iff_subset_not_subset, Finset.smul_finset_subset_smul_finset_iff]
          at h' ⊢
        exact h'))
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro g - h (rfl | rfl) t i - hh
        · simp [he] at hh
        · simp [hf] at hh)
    obtain rfl : n = 1 := by
      rw [Finset.card_pair hne] at hcard
      omega
    exact ⟨w, ε, finish w ε hw⟩
  · rw [hy1] at h2
    have hy := y.2.2 0 s0 hy0
    have hf : f.1.2 0 = Sum.inr i1 ∧ f.1.1.2 = (γ₂ : FreeGroup (Fin r)) * y.1.1.2 := by
      rcases hk : f.1.2 0 with s | i
      · simp only [edgeDatum, datumSmul, hk, Sum.elim_inl, Sum.elim_inr, Sum.map_inr,
          reduceCtorEq] at h2
      · simp only [edgeDatum, datumSmul, hk, Sum.elim_inr, Sum.map_inr, Sum.inr.injEq,
          Prod.mk.injEq] at h2
        exact ⟨by rw [h2.2], h2.1.symm⟩
    have hz2 : e.1.1.2 = (γ₂ : FreeGroup (Fin r)) * (y.1.1.2 * cond c (FreeGroup.of i1) 1) := by
      have := congrArg Prod.snd hz
      rw [he, hf.1, snd_mul_cond_inl, snd_mul_cond_inr, hf.2, mul_assoc] at this
      exact this
    have hT₂ : (γ₂ : FreeGroup (Fin r))⁻¹ * e.1.1.2 ∈ treeSet R s0.1 := by
      rw [hz2, inv_mul_cancel_left]
      cases c
      · simpa using hy.1
      · exact hy.2 1 i1 hy1
    have hγ := eq_of_mem_treeSet Γ' R hR₀ hD s0.2 hT₁ hT₂
    obtain ⟨n, w, ε, hcard, hw⟩ := cubeComplex_exists_cube {(e, b), (f, c)}
      (Finset.insert_nonempty _ _) hvp
      (pair_cases (P := fun (g h : (cubeComplex r L R).cube 1 × Bool) =>
        LabelPrecedes L (g.1.1.2 0) (h.1.1.2 0)) (by
        change LabelPrecedes L (e.1.2 0) (f.1.2 0)
        rw [he, hf.1]
        exact trivial))
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro g (rfl | rfl) h (rfl | rfl) t i hg hh
        · simp [he] at hh
        · change e.1.2 0 = Sum.inl t at hg
          rw [he, Sum.inl.injEq] at hg
          change f.1.2 0 = Sum.inr i at hh
          rw [hf.1, Sum.inr.injEq] at hh
          subst hg
          rw [← hh]
          change f.1.1.2 ∈ _ ∧ f.1.1.2 * _ ∈ _
          rw [hf.2, mul_assoc, ← hγ]
          exact ⟨(mul_mem_treeSet_iff hfree _ _ _).2 hy.1,
            (mul_mem_treeSet_iff hfree _ _ _).2 (hy.2 1 i1 hy1)⟩
        · simp [he] at hh
        · change f.1.2 0 = Sum.inl t at hg
          rw [hf.1] at hg
          exact absurd hg (by simp))
    obtain rfl : n = 1 := by
      rw [Finset.card_pair hne] at hcard
      omega
    exact ⟨w, ε, finish w ε hw⟩

theorem edgeLabel_face (x : (quotientComplex hL Γ' R hfree).cube 2) (i : Fin 2) :
    edgeLabel hL Γ' R hfree ((quotientComplex hL Γ' R hfree).face i false x) =
      edgeLabel hL Γ' R hfree ((quotientComplex hL Γ' R hfree).face i true x) := by
  obtain ⟨y, rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 2 x
  rw [← (quotientComplexMap hL Γ' R hfree).map_face,
    ← (quotientComplexMap hL Γ' R hfree).map_face]
  exact congrArg (datumOrbit hL Γ') (edgeDatum_face_false y i)

theorem edgeLabel_face_ne (x : (quotientComplex hL Γ' R hfree).cube 2) :
    edgeLabel hL Γ' R hfree ((quotientComplex hL Γ' R hfree).face 1 false x) ≠
      edgeLabel hL Γ' R hfree ((quotientComplex hL Γ' R hfree).face 0 false x) := by
  obtain ⟨y, rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 2 x
  rw [← (quotientComplexMap hL Γ' R hfree).map_face,
    ← (quotientComplexMap hL Γ' R hfree).map_face, edgeLabel_app, edgeLabel_app]
  intro h
  obtain ⟨γ, hγ⟩ := (datumOrbit_eq_iff hL Γ').1 h
  rw [edgeDatum_face_zero, edgeDatum_face_one] at hγ
  have hadm := y.2.1 0 1 (by decide)
  rcases hy0 : y.1.2 0 with s0 | i0 <;> rcases hy1 : y.1.2 1 with s1 | i1 <;>
    rw [hy0, hy1] at hadm hγ
  · simp only [Sum.elim_inl, datumSmul, Sum.map_inl, Sum.inl.injEq] at hγ
    have h1 := Finset.card_lt_card (hadm : s1.1 ⊂ s0.1)
    have h2 := congrArg (fun s : L.faces => s.1.card) hγ
    simp only [Finset.card_smul_finset] at h2
    omega
  · simp [datumSmul] at hγ
  · exact (hadm : False).elim
  · exact (hadm : False).elim

include hR₀ hD in
theorem edgeLabel_injective (e f : (quotientComplex hL Γ' R hfree).cube 1) (b : Bool)
    (hef : (quotientComplex hL Γ' R hfree).face 0 b e = (quotientComplex hL Γ' R hfree).face 0 b f)
    (hl : edgeLabel hL Γ' R hfree e = edgeLabel hL Γ' R hfree f) : e = f := by
  obtain ⟨e', rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 1 e
  obtain ⟨f', rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 1 f
  rw [← (quotientComplexMap hL Γ' R hfree).map_face,
    ← (quotientComplexMap hL Γ' R hfree).map_face] at hef
  obtain ⟨g, hg⟩ := (quotientComplexMap_eq_iff hL Γ' R hfree _ _).1 hef
  rw [edgeLabel_app, edgeLabel_app] at hl
  obtain ⟨γ, hγ⟩ := (datumOrbit_eq_iff hL Γ').1 hl
  have hface := (face_cubeSmul hL Γ' R hfree 0 b g f').trans hg
  have heq : cubeSmul hL Γ' R hfree g f' = e' := by
    refine cubeComplex_edge_eq hL Γ' R hfree hR₀ hD hface (γ * g.right⁻¹) ?_
    rw [edgeDatum_cubeSmul, ← datumSmul_mul, ← hγ]
    congr 1
    simp
  rw [← heq]
  exact ((quotientComplexMap_eq_iff hL Γ' R hfree _ _).2 ⟨g, rfl⟩)

include hR₀ hD in
theorem exists_square_quotientComplex (e f : (quotientComplex hL Γ' R hfree).cube 1) (b c : Bool)
    (hef : (quotientComplex hL Γ' R hfree).face 0 b e = (quotientComplex hL Γ' R hfree).face 0 c f)
    (hne : (e, b) ≠ (f, c)) (x : (quotientComplex hL Γ' R hfree).cube 2)
    (hx1 : edgeLabel hL Γ' R hfree ((quotientComplex hL Γ' R hfree).face 1 false x) =
      edgeLabel hL Γ' R hfree e)
    (hx2 : edgeLabel hL Γ' R hfree ((quotientComplex hL Γ' R hfree).face 0 false x) =
      edgeLabel hL Γ' R hfree f) :
    ∃ (y : (quotientComplex hL Γ' R hfree).cube 2) (ε : Fin 2 → Bool),
      Set.range ((quotientComplex hL Γ' R hfree).germ y ε) = {(e, b), (f, c)} := by
  obtain ⟨e', rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 1 e
  obtain ⟨f', rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 1 f
  obtain ⟨y, rfl⟩ := quotientComplexMap_surjective hL Γ' R hfree 2 x
  rw [← (quotientComplexMap hL Γ' R hfree).map_face,
    ← (quotientComplexMap hL Γ' R hfree).map_face] at hef
  obtain ⟨g, hg⟩ := (quotientComplexMap_eq_iff hL Γ' R hfree _ _).1 hef
  rw [← (quotientComplexMap hL Γ' R hfree).map_face, edgeLabel_app, edgeLabel_app] at hx1 hx2
  obtain ⟨γ₁, h1⟩ := (datumOrbit_eq_iff hL Γ').1 hx1.symm
  obtain ⟨γ₂, h2⟩ := (datumOrbit_eq_iff hL Γ').1 hx2.symm
  have hface := (face_cubeSmul hL Γ' R hfree 0 c g f').trans hg
  have hf'' : (quotientComplexMap hL Γ' R hfree).app 1 (cubeSmul hL Γ' R hfree g f') =
      (quotientComplexMap hL Γ' R hfree).app 1 f' :=
    (quotientComplexMap_eq_iff hL Γ' R hfree _ _).2 ⟨g, rfl⟩
  have hne' : (e', b) ≠ (cubeSmul hL Γ' R hfree g f', c) := fun h => hne (by
    rw [Prod.mk.injEq] at h ⊢
    exact ⟨by rw [h.1, hf''], h.2⟩)
  obtain ⟨w, ε, hw⟩ := cubeComplex_exists_square hL Γ' R hfree hR₀ hD hface.symm hne' y γ₁
    (g.right * γ₂) h1 (by rw [edgeDatum_cubeSmul, ← h2, ← datumSmul_mul]; rfl)
  refine ⟨(quotientComplexMap hL Γ' R hfree).app 2 w, ε, ?_⟩
  rw [Hom.range_germ_app, hw, Set.image_pair]
  simp only [Hom.germMap, hf'']

include hR₀ hD in
theorem isSpecial_quotientComplex : (quotientComplex hL Γ' R hfree).IsSpecial :=
  isSpecial_of_labelling (ℓ := edgeLabel hL Γ' R hfree)
    (isNonpositivelyCurved_quotientComplex hL Γ' R hfree) (edgeLabel_face hL Γ' R hfree)
    (edgeLabel_face_ne hL Γ' R hfree) (edgeLabel_injective hL Γ' R hfree hR₀ hD)
    (exists_square_quotientComplex hL Γ' R hfree hR₀ hD)

end

end B0096
